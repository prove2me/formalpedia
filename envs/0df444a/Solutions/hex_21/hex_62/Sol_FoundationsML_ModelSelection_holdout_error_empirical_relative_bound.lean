-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_empirical_relative_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:56:59.095119+00:00
-- url     : https://prove2.me/submissions/f22c3d42-c9ef-45ed-a537-3a07d40a03f9

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_04.hex_ed.Thm_FoundationsML_ModelSelection_holdout_error_relative_deviation_bound

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.MCEAux

/-- Solving `R ≤ r + √(c R)` for `R`: `R ≤ r + √(c r) + c`. -/
lemma solve_sqrt_ineq (R r c : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : R ≤ r + Real.sqrt (c * R)) : R ≤ r + Real.sqrt (c * r) + c := by
  set x := Real.sqrt R with hx
  set s := Real.sqrt r with hs
  set b := Real.sqrt c with hb
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = R := Real.sq_sqrt hR
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr
  have hb2 : b ^ 2 = c := Real.sq_sqrt hc
  rw [Real.sqrt_mul hc] at h ⊢
  rw [← hx, ← hb] at h
  rw [← hs, ← hb, ← hx2, ← hs2, ← hb2]
  rw [← hx2, ← hs2] at h
  by_contra hcon
  push_neg at hcon
  -- `x > s + b`
  have h1 : s + b < x := by
    by_contra h2
    push_neg at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 hb0]
  nlinarith [mul_le_mul_of_nonneg_left h1.le hb0, mul_nonneg hb0 hs0]

end FoundationsML.ModelSelection.MCEAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.MCEAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | GeneralizationError D c h ≤ EmpiricalError S c h +
          Real.sqrt (2 * EmpiricalError S c h * Real.log (1 / δ) / m) +
          2 * Real.log (1 / δ) / m}).toReal := by
  have hL0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_trans (holdout_error_relative_deviation_bound D c h hA m hm δ hδ0 hδ1)
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS
  simp only [Set.mem_setOf_eq] at hS ⊢
  have hR0 : 0 ≤ GeneralizationError D c h := ENNReal.toReal_nonneg
  have hr0 : 0 ≤ EmpiricalError S c h := by unfold EmpiricalError; positivity
  have e1 : 2 * GeneralizationError D c h * Real.log (1 / δ) / m =
      (2 * Real.log (1 / δ) / m) * GeneralizationError D c h := by ring
  have e2 : 2 * EmpiricalError S c h * Real.log (1 / δ) / m =
      (2 * Real.log (1 / δ) / m) * EmpiricalError S c h := by ring
  rw [e1] at hS
  rw [e2]
  exact solve_sqrt_ineq _ _ _ hR0 hr0 (by positivity) hS
