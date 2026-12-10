-- Prove2me | solution 1 for Mata2024.Bridges.clippedBandPayoffLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:11:04.315044+00:00
-- url     : https://prove2.me/submissions/0b92fe6b-b568-4c80-b6ac-4466fa525331

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open Set Filter Mata2024
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution (b α r β : ℝ) (hb : 0≤b) (hC : 0≤β*α/r)
    (w : ℝ→ℝ) (hw : Payoff w α r β) :
    LipschitzWith ⟨β*α/r,hC⟩ (fun x => w (max 0 (min b x))) := by
  let c (x : ℝ) := max 0 (min b x)
  have hc : LipschitzWith 1 c := (LipschitzWith.id.const_min b).const_max 0
  have hC0 (x : ℝ) : 0≤c x := le_max_left _ _
  have hab (x y : ℝ) : |w (c x)-w (c y)| ≤ (β*α/r)*|c x-c y| := by
    rcases le_total (c x) (c y) with h|h
    · obtain ⟨h₁,h₂⟩ := hw.2.2.2.1 (c x) (hC0 x) (c y) h
      rw [abs_sub_comm (w (c x)),abs_sub_comm (c x),abs_of_nonneg h₁,abs_of_nonneg (sub_nonneg.mpr h)]
      exact h₂
    · obtain ⟨h₁,h₂⟩ := hw.2.2.2.1 (c y) (hC0 y) (c x) h
      rw [abs_of_nonneg h₁,abs_of_nonneg (sub_nonneg.mpr h)]
      exact h₂
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  have H := hc.dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at H
  exact (hab x y).trans (mul_le_mul_of_nonneg_left H hC)
