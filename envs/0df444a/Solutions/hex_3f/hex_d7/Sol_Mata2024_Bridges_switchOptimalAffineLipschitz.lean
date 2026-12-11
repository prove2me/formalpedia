-- Prove2me | solution 1 for Mata2024.Bridges.switchOptimalAffineLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:42.142552+00:00
-- url     : https://prove2.me/submissions/291b3bd4-9e26-446a-89df-53129c7ad590

import Theorems.hex_f9.hex_25.Thm_Mata2024_Bridges_switchOptimalValueSlopes
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (i : E) :
    let f (z : ℝ) := affineExtend β (V S β) z i
    LipschitzWith β.toNNReal f ∧ ∀ z, |f z| ≤ |V S β 0 i|+β*|z| := by
  dsimp only
  let f (z : ℝ) := affineExtend β (V S β) z i
  have hb : 0 ≤ β := by linarith
  have H (x y : ℝ) (h : x≤y) : 0 ≤ f y-f x ∧ f y-f x ≤ β*(y-x) := by
    rcases le_or_gt y 0 with hY | hY
    · have hX := h.trans hY
      have E : f y-f x = β*(y-x) := by simp [f,affineExtend,hX,hY]; ring
      rw [E]
      exact ⟨mul_nonneg hb (sub_nonneg.mpr h),le_rfl⟩
    · rcases le_or_gt x 0 with hX | hX
      · have hs := Mata2024.Bridges.switchOptimalValueSlopes S hS β hβ i 0 y le_rfl hY.le
        simp only [f,affineExtend,if_pos hX,if_neg hY.not_ge]
        have he : 0 ≤ β * (-x) := mul_nonneg hb (neg_nonneg.mpr hX)
        constructor <;> nlinarith [hs.1,hs.2]
      · have hs := Mata2024.Bridges.switchOptimalValueSlopes S hS β hβ i x y hX.le h
        simp only [f,affineExtend,if_neg hY.not_ge,if_neg hX.not_ge]
        exact ⟨(sub_nonneg.mpr h).trans hs.1,hs.2⟩
  have hL : LipschitzWith β.toNNReal f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq,Real.coe_toNNReal _ hb]
    by_cases h : x≤y
    · rw [abs_sub_comm (f x) (f y),abs_of_nonneg (H x y h).1,abs_sub_comm x y,
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact (H x y h).2
    · have h' := (lt_of_not_ge h).le
      rw [abs_of_nonneg (H y x h').1,abs_of_nonneg (sub_nonneg.mpr h')]
      exact (H y x h').2
  refine ⟨hL,?_⟩
  intro z
  have h := hL.dist_le_mul z 0
  have hz : f 0 = V S β 0 i := by simp [f,affineExtend]
  rw [Real.dist_eq,Real.dist_eq,sub_zero,Real.coe_toNNReal _ hb,hz] at h
  have Ha := abs_add_le (f z - f 0) (f 0)
  rw [sub_add_cancel,hz] at Ha
  linarith
