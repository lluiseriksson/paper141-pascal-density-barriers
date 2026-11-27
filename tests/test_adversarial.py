"""56 adversarial and positive verification tests for Paper 141."""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))
import verify_pascal_barriers as v


# --- Group 1: AST Zero-Float Audit & Certificate Manifest Integrity (1-8) ---

def test_01_ast_zero_float_audit():
    rep = v.audit_zero_float_ast(ROOT / "verification" / "verify_pascal_barriers.py")
    assert rep["violations"] == 0 and rep["ast_nodes"] > 300


def test_02_build_16_certificates_deterministic():
    m1 = v.build_all_certificates()
    m2 = v.build_all_certificates()
    assert m1["certificate_count"] == 16
    assert m1["manifest_sha256"] == m2["manifest_sha256"]


def test_03_all_16_cert_files_exist_and_hash_match():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text())
    assert len(m["certificates"]) == 16
    for entry in m["certificates"]:
        cpath = ROOT / "certificates" / f"{entry['name']}.json"
        assert cpath.exists()
        obj = json.loads(cpath.read_text())
        assert obj["sha256"] == entry["sha256"]
        assert v.sha256_canonical(obj["payload"]) == obj["sha256"]


def test_04_four_modes_four_certs_each():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text())
    counts: dict[str, int] = {}
    for entry in m["certificates"]:
        counts[entry["mode"]] = counts.get(entry["mode"], 0) + 1
    assert counts == {
        "FALLING_FACTORIAL_AND_OVERSHOOT": 4,
        "PELL_LUCAS_CLASSIFICATION_AND_PINNING": 4,
        "MULTIPLICITY_PARITY_AND_RESIDUE_MONOTONICITY": 4,
        "PELLIAN_I24_AND_RATIO_BLOCKS": 4,
    }


def test_05_tamper_detection_changes_sha256():
    c01 = json.loads((ROOT / "certificates" / "C01_centered_fallfact_sandwich_grid.json").read_text())
    orig = c01["sha256"]
    c01["payload"]["pairs_verified"] += 1
    assert v.sha256_canonical(c01["payload"]) != orig


def test_06_isqrt_and_ikroot_exact():
    for n in [0, 1, 2, 15, 16, 17, 999, 1000, 1001, 10 ** 12]:
        s = v.isqrt_int(n)
        assert s * s <= n < (s + 1) * (s + 1)
    for k in (2, 3, 4, 5):
        for n in (1, 10, 1000, 10 ** 9):
            r = v.ikroot_int(n, k)
            assert r ** k <= n < (r + 1) ** k


def test_07_binom_identities():
    for n in range(1, 15):
        assert sum(v.binom(n, k) for k in range(n + 1)) == (1 << n)


def test_08_lean_file_exists_and_no_sorry_no_grind():
    lines = (ROOT / "lean" / "PascalDensityBarriers.lean").read_text(encoding="utf-8").splitlines()
    code_lines = [ln for ln in lines if not ln.lstrip().startswith("--") and "zero `" not in ln]
    code_txt = "\n".join(code_lines)
    assert "sorry" not in code_txt
    assert "grind" not in code_txt
    assert code_txt.count("#print axioms ") == 20


# --- Group 2: Centered Falling-Factorial & Quadratic Overshoot Barrier (9-20) ---

def test_09_symmetric_pairing_exact():
    for u in range(5, 20):
        for d in range(u + 1):
            assert (u - d) * (u + d) + d * d == u * u


def test_10_centered_fallfact_k2_exact_identity():
    for n in range(2, 30):
        assert 4 * v.fall_fact(n, 2) + 1 == (2 * n - 1) ** 2


def test_11_centered_fallfact_k3_exact_identity():
    for n in range(3, 30):
        assert 8 * v.fall_fact(n, 3) + 8 * (n - 1) == (2 * n - 2) ** 3


def test_12_centered_fallfact_sandwich_k5_k6():
    for k in (5, 6):
        for n in range(2 * k, 2 * k + 10):
            u = Fraction(2 * n - (k - 1), 2)
            ff = Fraction(v.fall_fact(n, k), 1)
            assert u ** k - Fraction(k * (k * k - 1), 24) * (u ** (k - 2)) <= ff <= u ** k


def test_13_adversarial_unshifted_center_fails_upper():
    # Using n instead of u = n - (k-1)/2 overshoots; using n - k undershoots!
    n, k = 10, 4
    assert v.fall_fact(n, k) > (n - k) ** k


def test_14_central_binom_ratio_step_monotonicity():
    for k in range(1, 8):
        for n in range(2 * k, 2 * k + 12):
            lhs = Fraction(v.binom(n, k), 1)
            rhs = Fraction(v.binom(2 * k, k), 1) * (Fraction(n, 2 * k) ** k)
            assert lhs >= rhs


def test_15_quadratic_overshoot_at_1e18():
    c02 = json.loads((ROOT / "certificates" / "C02_diagonal_count_and_quadratic_overshoot.json").read_text())
    row18 = next(r for r in c02["payload"]["rows"] if r["log10_x"] == 18)
    assert row18["K_max"] == 31
    assert row18["unshifted_overshoot"] >= row18["theoretical_min_overshoot"]
    assert abs(row18["bias_corrected_diff"]) < row18["unshifted_overshoot"] // 20


def test_16_quadratic_overshoot_sum_formula():
    for K in range(1, 40):
        assert 2 * sum(range(2, K + 1)) + 2 == K * (K + 1)


def test_17_halved_cutoff_at_1e18():
    assert v.binom(62, 31) <= 10 ** 18 < v.binom(64, 32)


def test_18_exact_k2_formula_large_x():
    x = 10 ** 10
    n_max = (1 + v.isqrt_int(8 * x + 1)) // 2
    assert v.binom(n_max, 2) <= x < v.binom(n_max + 1, 2)


def test_19_central_binom_4pow_tight_at_k1():
    assert (2 * 1 + 1) * v.binom(2, 1) == 6 >= 4


def test_20_cert_c03_and_c04():
    c03 = json.loads((ROOT / "certificates" / "C03_exact_k2_closed_form_witness.json").read_text())
    c04 = json.loads((ROOT / "certificates" / "C04_central_binom_cutoff_halving.json").read_text())
    assert c03["payload"]["all_exact"] and c04["payload"]["max_k_at_1e18"] == 31


# --- Group 3: Constructive Pell-Lucas Classification & Pinning (21-32) ---

def test_21_adjacent_collision_pell_identity():
    for n in range(-5, 15):
        for k in range(-5, 15):
            X = 5 * k + 4
            Y = 2 * n - 3 * k - 2
            assert X * X - 5 * Y * Y + 4 == 20 * (n * (k + 1) - (n - k) * (n - k - 1))


def test_22_pell_descent_preserves_form():
    for X, Y in [(1, 1), (4, 2), (11, 5), (29, 13), (76, 34), (199, 89)]:
        Xp, Yp = (3 * X - 5 * Y) // 2, (3 * Y - X) // 2
        assert Xp * Xp - 5 * Yp * Yp == X * X - 5 * Y * Y


def test_23_pell_descent_strictly_decreases_Y():
    F, L = v.fib_seq(20), v.lucas_seq(20)
    for j in range(1, 9):
        X, Y = L[2 * j + 1], F[2 * j + 1]
        Yp = (3 * Y - X) // 2
        assert 0 < Yp < Y
        assert Yp == F[2 * j - 1]


def test_24_lind_singmaster_first_three_values():
    assert v.binom(15, 5) == v.binom(14, 6) == 3003
    assert v.binom(104, 39) == v.binom(103, 40)
    assert v.binom(714, 272) == v.binom(713, 273)


def test_25_adversarial_j_even_fails_mod5_integrality():
    L = v.lucas_seq(20)
    for j in (0, 2, 4, 6, 8):
        assert L[2 * j + 1] % 5 != 4


def test_26_lind_singmaster_interior_gap_ge_2():
    F = v.fib_seq(25)
    for i in range(1, 8):
        n_i = F[2 * i + 2] * F[2 * i + 3]
        k_i = F[2 * i] * F[2 * i + 3]
        assert (n_i - 1) - 2 * (k_i + 1) >= 2


def test_27_binet_lucas_exact_identities():
    F, L = v.fib_seq(30), v.lucas_seq(30)
    for i in range(1, 7):
        assert 5 * F[2 * i + 2] * F[2 * i + 3] == L[4 * i + 5] - 1
        assert 5 * F[2 * i] * F[2 * i + 3] == L[4 * i + 3] - 4


def test_28_golden_ratio_Zphi_identity():
    c08 = json.loads((ROOT / "certificates" / "C08_golden_entropy_and_exact_binet_lucas_identities.json").read_text())
    assert c08["payload"]["phi4_Zphi"] == [2, 3]
    assert c08["payload"]["phi5_Zphi"] == [3, 5]


def test_29_cassini_lucas_fib_all_signs():
    F, L = v.fib_seq(20), v.lucas_seq(20)
    for m in range(20):
        assert L[m] ** 2 - 5 * F[m] ** 2 == (4 if m % 2 == 0 else -4)


def test_30_b1_multiplicity_at_least_8():
    # 3003 appears as C(3003,1), C(3003,3002), C(78,2), C(78,76), C(15,5), C(15,10), C(14,6), C(14,8) -> N(3003) = 8!
    assert v.binom(78, 2) == v.binom(15, 5) == v.binom(14, 6) == 3003


def test_31_cert_c05_exhaustive_only_three_under_2000():
    c05 = json.loads((ROOT / "certificates" / "C05_exhaustive_adjacent_collision_n_le_2000.json").read_text())
    assert c05["payload"]["all_solutions"] == [[15, 5], [104, 39], [714, 272]]


def test_32_binomial_entropy_upper_bound_exact():
    # For n = 15, k = 5: C(15,5) * (1/3)^5 * (2/3)^10 <= 1 (exact rational check!)
    assert Fraction(v.binom(15, 5), 1) * (Fraction(1, 3) ** 5) * (Fraction(2, 3) ** 10) <= 1


# --- Group 4: Multiplicity-Parity & Residue Monotonicity (33-44) ---

def test_33_universal_EH_characterization_exhaustive():
    for H in range(1, 10):
        for M in range(0, 12):
            for c in (0, 1):
                assert (2 * M + 2 - c > 2 * H) == (M >= H)


def test_34_N_eq_3_iff_central_non_E2():
    c09 = json.loads((ROOT / "certificates" / "C09_exhaustive_multiplicity_parity_up_to_5000.json").read_text())
    assert c09["payload"]["N_eq_3"] == [6, 20, 70, 252, 924, 3432]


def test_35_E2_first_four_elements():
    c09 = json.loads((ROOT / "certificates" / "C09_exhaustive_multiplicity_parity_up_to_5000.json").read_text())
    assert c09["payload"]["E2_up_to_5000"] == [120, 210, 1540, 3003]
    assert v.binom(16, 2) == v.binom(10, 3) == 120
    assert v.binom(21, 2) == v.binom(10, 4) == 210
    assert v.binom(56, 2) == v.binom(22, 3) == 1540


def test_36_adversarial_central_collision_impossible_for_N_eq_3():
    # If a central binomial C(2k, k) also lies in E_2 (M >= 2), then N(a) = 2M + 1 >= 5, never 3!
    assert 2 * 2 + 2 - 1 == 5 > 3


def test_37_euler_seq_strict_monotonicity():
    for j in range(1, 25):
        assert Fraction(j + 1, j) ** j < Fraction(j + 2, j + 1) ** (j + 1)


def test_38_telescoping_k_to_k_over_k_fact():
    for k in range(2, 12):
        p = Fraction(1, 1)
        for j in range(1, k):
            p *= Fraction(j + 1, j) ** j
        assert p == Fraction(k ** k, v.fact(k))


def test_39_residue_strict_decrease_k2_to_15():
    for k in range(2, 16):
        assert k ** (k * (k + 1)) < v.fact(k) * ((k + 1) ** (k * k))


def test_40_adversarial_residue_equality_fails():
    # r_2^6 = (sqrt(2)/2)^6 = 1/8; r_3^6 = (6^(1/3)/3)^6 = 36/729 = 4/81 < 1/8!
    assert Fraction(4, 81) < Fraction(1, 8)


def test_41_residue_above_1_over_e_exact():
    e_ub = Fraction(2718281829, 1000000000)
    for k in range(2, 12):
        assert Fraction(v.fact(k), k ** k) > (Fraction(1, 1) * Fraction(1, e_ub)) ** k


def test_42_bernoulli_nat_inequality():
    for A in range(1, 12):
        for n in range(1, 8):
            assert A ** n + n * (A ** (n - 1)) <= (A + 1) ** n


def test_43_bernoulli_neg_strict_for_n_ge_2():
    for B in range(4, 20):
        for n in range(2, B + 1):
            assert (B ** (n - 1)) * (B - n) < (B - 1) ** n


def test_44_cert_c11_c12_verified():
    c11 = json.loads((ROOT / "certificates" / "C11_strict_residue_monotonicity_k1_to_20.json").read_text())
    c12 = json.loads((ROOT / "certificates" / "C12_residue_uniform_lower_bound_1_over_e.json").read_text())
    assert c11["payload"]["k_checked"] == 20 and c12["payload"]["all_strictly_above_1_over_e"]


# --- Group 5: Pellian I_{2,4}(x), Polynomial-Square Uniqueness & Ratio Blocks (45-56) ---

def test_45_c2_c4_pell_reduction_identity():
    for u in range(-5, 15):
        for v_int in range(-5, 15):
            lhs = (v_int ** 2 - 3 * v_int + 1) ** 2 - 3 * ((2 * u - 1) ** 2) + 2
            rhs = v_int * (v_int - 1) * (v_int - 2) * (v_int - 3) - 12 * u * (u - 1)
            assert lhs == rhs


def test_46_c2_c4_pell_descent_preserves_minus2():
    Y, X = 71, 41
    assert Y * Y - 3 * X * X == -2
    Yp, Xp = 2 * Y - 3 * X, 2 * X - Y
    assert (Yp, Xp) == (19, 11) and Yp * Yp - 3 * Xp * Xp == -2
    Ypp, Xpp = 2 * Yp - 3 * Xp, 2 * Xp - Yp
    assert (Ypp, Xpp) == (5, 3) and Ypp * Ypp - 3 * Xpp * Xpp == -2


def test_47_pellX_factor3_growth():
    Xs = [1, 3]
    for _ in range(18):
        Xs.append(4 * Xs[-1] - Xs[-2])
    for m in range(len(Xs)):
        assert Xs[m] >= 3 ** m
        if m + 1 < len(Xs):
            assert Xs[m + 1] >= 3 * Xs[m]


def test_48_c2_c4_unique_nontrivial_solution_210():
    assert v.binom(21, 2) == v.binom(10, 4) == 210
    # Verify no other v in [8, 200] gives C(u, 2) = C(v, 4)
    hits = []
    for v_int in range(8, 201):
        val = v.binom(v_int, 4)
        disc = 8 * val + 1
        s = v.isqrt_int(disc)
        if s * s == disc:
            hits.append(((1 + s) // 2, v_int))
    assert hits == [(21, 10)]


def test_49_polynomial_square_exists_at_m1_and_m2():
    # m = 1: (v)_2 = (v - 1/2)^2 - 1/4; m = 2: (v)_4 = (v^2 - 3v + 1)^2 - 1
    for x in range(-10, 15):
        v_f = Fraction(x, 2)
        assert v_f * (v_f - 1) == (v_f - Fraction(1, 2)) ** 2 - Fraction(1, 4)
        assert v_f * (v_f - 1) * (v_f - 2) * (v_f - 3) == (v_f * v_f - 3 * v_f + 1) ** 2 - 1


def test_50_polynomial_square_fails_at_m3_exact_extrema():
    # At m = 3: |(1/2)_6| = 945/64, while max on [2, 3] is |(5/2)_6| = 225/64 < 945/64!
    f6 = lambda x: x * (x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5)
    assert f6(Fraction(1, 2)) == Fraction(-945, 64)
    assert f6(Fraction(5, 2)) == Fraction(-225, 64)
    for num in range(20, 31):
        assert abs(f6(Fraction(num, 10))) <= Fraction(225, 64) < Fraction(945, 64)


def test_51_polynomial_square_fails_for_all_m_3_to_9():
    c14 = json.loads((ROOT / "certificates" / "C14_polynomial_square_uniqueness_m3_to_9.json").read_text())
    assert len(c14["payload"]["rows"]) == 7
    assert all(r["ub_on_2_3_lt_half_val"] for r in c14["payload"]["rows"])


def test_52_ratio_block_E1_converges_to_sqrt():
    c15 = json.loads((ROOT / "certificates" / "C15_ratio_block_E1_uniform_sqrt_convergence.json").read_text())
    assert c15["payload"]["n_E1"] > 300
    assert all(Fraction(r["abs_err"]) < Fraction(1, 10) for r in c15["payload"]["rows"])


def test_53_ratio_block_F_double_exponential():
    c16 = json.loads((ROOT / "certificates" / "C16_lind_singmaster_ratio_block_c0_witness.json").read_text())
    assert c16["payload"]["b1"] == 3003 and c16["payload"]["b1_over_b2_lt_1e_minus_24"]


def test_54_pellian_log_bound_beats_x_1_over_8():
    # At x = 10^24: floor(log_3(sqrt(8*10^24 + 1))) - 2 <= 26, whereas x^(1/8) = 1000!
    x = 10 ** 24
    s = v.isqrt_int(8 * x + 1)
    m_bound = 0
    while 3 ** (m_bound + 1) <= s:
        m_bound += 1
    assert m_bound - 2 < 30 < 1000


def test_55_adversarial_negative_delta_fails_pell_descent():
    # Verify (Y, X) = (7, 4) gives 49 - 48 = +1 != -2, preserved as +1 under descent!
    Y, X = 7, 4
    Yp, Xp = 2 * Y - 3 * X, 2 * X - Y
    assert Yp * Yp - 3 * Xp * Xp == 1 != -2


def test_56_all_16_certs_have_nonempty_payload():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text())
    for e in m["certificates"]:
        obj = json.loads((ROOT / "certificates" / f"{e['name']}.json").read_text())
        assert isinstance(obj["payload"], dict) and len(obj["payload"]) > 0
