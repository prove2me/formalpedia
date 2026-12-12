-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.two_corner_cosh_envelope_and_exact_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:33:34.097517+00:00
-- url     : https://prove2.me/submissions/ff7e5d15-bcfa-4f37-a223-8f0524e3e8b2

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution
    (dn dd cn cd A B E : Int)
    (hdd : 0 < dd) (hd1 : dd ≤ dn) (hcd : 0 < cd) (hdc : dn * cd ≤ cn * dd)
    (hB : 0 < B) (hBA : B < A) (hE : 0 < E) :
    -- 1. Exact cosh monotonicity: d + 1/d <= c + 1/c
    (dn * dn + dd * dd) * (cn * cd) ≤ (cn * cn + cd * cd) * (dn * dd) ∧
    -- 2. Exact finite-ε two-corner gap decomposition identity (cleared denominators A*(A+E)):
    A * (A + E - B) = (A - B) * (A + E) + B * E ∧
    -- 3. Strict finite-ε gap upper bound (A*(A+E) > 0):
    (A - B) * (A + E) + B * E < (A - B) * (A + E) + A * E ∧
    0 < A * (A + E) := by
  have hdn : 0 < dn := by omega
  have hcn : 0 < cn := by
    have hprod : 0 < cn * dd := by
      have : 0 < dn * cd := Int.mul_pos hdn hcd
      omega
    by_cases h : 0 < cn
    · exact h
    · have hle : 0 ≤ (-cn) * dd := Int.mul_nonneg (by omega) (by omega)
      have heq : (-cn) * dd = -(cn * dd) := by grind
      omega
  have hc_ge_1 : cd ≤ cn := by
    have h1 : dd * cd ≤ dn * cd := Int.mul_le_mul_of_nonneg_right hd1 (by omega)
    have h2 : dd * cd ≤ cn * dd := by omega
    by_cases h : cd ≤ cn
    · exact h
    · have hp : 0 < (cd - cn) * dd := Int.mul_pos (by omega) hdd
      have heq : (cd - cn) * dd = dd * cd - cn * dd := by grind
      omega
  have hfac1 : 0 ≤ cn * dd - dn * cd := by omega
  have hfac2 : 0 ≤ dn * cn - dd * cd := by
    have h1 : dd * cd ≤ dn * cd := Int.mul_le_mul_of_nonneg_right hd1 (by omega)
    have h2 : dn * cd ≤ dn * cn := Int.mul_le_mul_of_nonneg_left hc_ge_1 (by omega)
    omega
  have hdiff : (cn * cn + cd * cd) * (dn * dd) - (dn * dn + dd * dd) * (cn * cd) =
      (cn * dd - dn * cd) * (dn * cn - dd * cd) := by grind
  have hprod_nn : 0 ≤ (cn * dd - dn * cd) * (dn * cn - dd * cd) := Int.mul_nonneg hfac1 hfac2
  have hBE_lt_AE : B * E < A * E := Int.mul_lt_mul_of_pos_right hBA hE
  refine ⟨by omega, by grind, by omega, Int.mul_pos (by omega) (by omega)⟩
