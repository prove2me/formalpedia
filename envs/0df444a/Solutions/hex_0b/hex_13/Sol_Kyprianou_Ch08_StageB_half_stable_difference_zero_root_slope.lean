-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.half_stable_difference_zero_root_slope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:48:31.580173+00:00
-- url     : https://prove2.me/submissions/1cbb4720-966e-4111-a806-ae85fbab5919

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- At zero calendar discount the unit-drift half-stable clock difference
has largest Laplace root two and its finite right slope there is one half. -/
theorem solution :
    let ψ : ℝ → ℝ := fun β => β - Real.sqrt (2 * β)
    Phi ψ 0 = 2 ∧ HasFiniteRightSlopeAt ψ (Phi ψ 0) ∧
      selectedRightSlope ψ (Phi ψ 0) = (1 / 2 : ℝ) := by
  intro ψ
  have h2 : (2 : ℝ) ∈ RightRootSet ψ 0 := by
    refine ⟨by norm_num, ?_⟩
    change (2 : ℝ) - Real.sqrt (2 * 2) = 0
    have hs : Real.sqrt (2 * 2 : ℝ) = 2 := by norm_num
    rw [hs, sub_self]
  have hBound (x : ℝ) (hx : x ∈ RightRootSet ψ 0) : x ≤ 2 := by
    have h0 : 0 ≤ x := hx.1
    have hr : x - Real.sqrt (2 * x) = 0 := hx.2
    have he : x = Real.sqrt (2 * x) := sub_eq_zero.mp hr
    have hSq : x * x = 2 * x := by
      have hs := Real.sq_sqrt (show 0 ≤ 2 * x by positivity)
      rw [← he] at hs
      nlinarith
    have hCases : x = 0 ∨ x = 2 := by
      rcases mul_eq_zero.mp (show x * (x - 2) = 0 by nlinarith) with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hCases with h | h <;> rw [h] <;> norm_num
  have hΦ : Phi ψ 0 = 2 := by
    unfold Phi
    exact le_antisymm (csSup_le ⟨2, h2⟩ hBound)
      (le_csSup ⟨2, fun x hx => hBound x hx⟩ h2)
  have hDer : HasDerivAt ψ (1 / 2 : ℝ) 2 := by
    have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).const_mul 2
    have hs := (Real.hasDerivAt_sqrt (show 2 * (2 : ℝ) ≠ 0 by norm_num)).comp 2 ha
    have hf := (hasDerivAt_id (2 : ℝ)).sub hs
    have hval : (1 : ℝ) - (1 / (2 * Real.sqrt (2 * 2))) * 2 = 1 / 2 := by norm_num
    change HasDerivAt (id - fun x : ℝ => Real.sqrt (2 * x)) (1 / 2 : ℝ) 2
    simpa only [hval, Function.comp_def] using hf
  have hLim : Tendsto (fun z : ℝ => (ψ (2 + z) - ψ 2) / z)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (1/2 : ℝ)) := by
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using hDer.tendsto_slope_zero_right
  have hUnique : Tendsto (fun z : ℝ => (ψ (2 + z) - ψ 2) / z)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (selectedRightSlope ψ 2)) := by
    unfold selectedRightSlope
    exact Classical.epsilon_spec (p := fun d : ℝ =>
      Tendsto (fun z : ℝ => (ψ (2 + z) - ψ 2) / z) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 d))
      ⟨(1 / 2 : ℝ), hLim⟩
  refine ⟨hΦ, ?_, ?_⟩ <;> rw [hΦ]
  · exact ⟨1/2, hLim⟩
  · exact tendsto_nhds_unique hUnique hLim
