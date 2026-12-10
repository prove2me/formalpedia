-- Prove2me | solution 1 for Mata2024.Bridges.monotoneLipschitzBspace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:42:51.614054+00:00
-- url     : https://prove2.me/submissions/4d34c7ab-dd55-4c6e-b36b-f16b3374198b

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {E : Type} (f : ℝ → E → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i x y, 0 ≤ x → x ≤ y → 0 ≤ f y i-f x i ∧ f y i-f x i ≤ K*(y-x)) :
    Bspace f := by
  intro i
  have H (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      |f x i-f y i| ≤ K*|x-y| := by
    by_cases hxy : x ≤ y
    · obtain ⟨hl,hu⟩ := h i x y hx hxy
      rw [abs_sub_comm (f x i) (f y i),abs_of_nonneg hl,abs_sub_comm x y,
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hu
    · obtain ⟨hl,hu⟩ := h i y x hy (le_of_not_ge hxy)
      rw [abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy))]
      exact hu
  have hL : LipschitzOnWith K.toNNReal (fun x => f x i) (Ici 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq,Real.coe_toNNReal _ hK] using H x y hx hy
  refine ⟨hL.continuousOn,|f 0 i|+K,fun x hx => ?_⟩
  have hE := H x 0 hx le_rfl
  rw [sub_zero,abs_of_nonneg hx] at hE
  have hA := abs_add_le (f x i-f 0 i) (f 0 i)
  rw [sub_add_cancel] at hA
  nlinarith [mul_nonneg (abs_nonneg (f 0 i)) hx,abs_nonneg (f 0 i)]
