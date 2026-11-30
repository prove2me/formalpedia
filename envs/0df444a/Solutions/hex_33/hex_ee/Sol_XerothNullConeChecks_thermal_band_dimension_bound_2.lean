-- Prove2me | solution 2 for XerothNullConeChecks.thermal_band_dimension_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:20:18.962362+00:00
-- url     : https://prove2.me/submissions/7bd2c194-4de5-45d1-ad45-d249bb7b4fbf

import Theorems.hex_25.hex_16.Thm_NullConeCut_finrank_le_of_cofinal_quarter_gap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open scoped BigOperators

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (e : HilbertBasis ι ℂ H)
    (β Λ Z : ℝ) (_hβ : 0 < β) (_hΛ : 0 ≤ Λ) (T : H →L[ℂ] H)
    (floor : ∀ i, Real.exp (-(β * Λ)) ≤ (inner ℂ (e i) (T (e i))).re)
    (traceBound : ∀ P : Finset ι, (∑ i ∈ P, (inner ℂ (e i) (T (e i))).re) ≤ Z) :
    FiniteDimensional ℂ H ∧ (Module.finrank ℂ H : ℝ) ≤ Real.exp (β * Λ) * Z := by
  classical
  let c := Real.exp (-(β * Λ))
  let w : ι → ℝ := fun i => (inner ℂ (e i) (T (e i))).re
  have hc : 0 < c := Real.exp_pos _
  have hw : ∀ i, 0 ≤ w i := fun i => hc.le.trans (floor i)
  have bound := NullConeCut.finrank_le_of_cofinal_quarter_gap e w (fun _ => 1)
    (fun P => -(∑ i ∈ P, w i)) (c := c) (δ := 4) (B := Z) hc (by norm_num) floor (by
      intro P
      refine ⟨P, Finset.Subset.rfl, by norm_num, by ring, ?_⟩
      rw [abs_neg, abs_of_nonneg (Finset.sum_nonneg (fun i _ => hw i))]
      exact traceBound P)
  refine ⟨bound.1, bound.2.trans_eq ?_⟩
  calc
    4 * Z / (c * 4) = Z / c := by field_simp [hc.ne']
    _ = Real.exp (β * Λ) * Z := by
      dsimp [c]
      rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
