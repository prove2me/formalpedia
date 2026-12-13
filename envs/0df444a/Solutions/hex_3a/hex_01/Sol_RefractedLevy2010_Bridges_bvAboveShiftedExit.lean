-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvAboveShiftedExit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:59:35.76721+00:00
-- url     : https://prove2.me/submissions/3c58db42-66bb-415d-8566-63808772d266

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_e7.hex_48.Thm_RefractedLevy2010_Bridges_bvRefractionAboveThreshold
import Theorems.hex_a0.hex_9d.Thm_RefractedLevy2010_Bridges_passageComparisonUntilLower
import Theorems.hex_e8.hex_a7.Thm_RefractedLevy2010_Bridges_classicalUpperExitExact

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q) (V : ℝ → ℝ)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : b < a) (hxa : x ≤ a) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U b ω} = V (x-b)/V (a-b) := by
  obtain ⟨Y,hY,_,_,hψ,hd⟩ := Bridges.subtractDeterministicDrift X δ
  let Z (t : ℝ≥0) (ω : Ω) := x+X.X t ω-δ*(t : ℝ)
  have hUe : ∀ᵐ ω ∂P, (upper U a ω < lower U b ω ↔ upper Z a ω < lower Z b ω) ∧
      (upper U a ω < lower U b ω → upper U a ω = upper Z a ω) :=
    (Bridges.bvRefractionAboveThreshold X δ b x hδ hBV U hU).mono fun ω hh =>
      (Bridges.passageComparisonUntilLower U Z ω a b hh.2.1 hh.2.2).2
  have hEq : exitValue P q (upper U a) {ω | upper U a ω < lower U b ω} =
      exitValue P q (upper Z a) {ω | upper Z a ω < lower Z b ω} := by
    unfold exitValue
    apply integral_congr_ae
    filter_upwards [hUe] with ω hw
    by_cases h : upper U a ω < lower U b ω
    · have he := hw.2 h
      have hz := hw.1.mp h
      have hh : upper Z a ω < lower U b ω := he ▸ h
      simp [hh,hz,he]
    · have h' : ¬ upper Z a ω < lower Z b ω := fun hz => h (hw.1.mpr hz)
      simp only [mem_setOf_eq, h,h',false_and,if_false]
  have hVY : IsScaleFunction Y q V := by
    unfold IsScaleFunction IsScale at *
    exact ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,fun θ hθ hqθ => by
      rw [hψ] at hqθ ⊢
      obtain ⟨hi,he⟩ := hV.2.2.2.2 θ hθ hqθ
      exact ⟨by simpa only [neg_mul] using hi,by simpa only [neg_mul] using he⟩⟩
  have hYnon : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    rw [hd] at H
    exact (sub_pos.mpr (hδ.2 hBV)).not_ge H.2
  have hC := Bridges.classicalUpperExitExact Y hYnon q hq V hVY (a-b) (sub_pos.mpr ha)
    (x-b) (sub_le_sub_right hxa b)
  dsimp only at hC
  have hUt : upper (baseProcess Y (x-b)) (a-b) = upper Z a := by
    funext ω
    have hr (s : ℝ≥0) : a-b < x-b+Y.X s ω ↔ a < Z s ω := by
      rw [hY s ω]
      dsimp [Z]
      constructor <;> intro h <;> linarith
    simp only [upper,baseProcess,hr]
  have hLt : lower (baseProcess Y (x-b)) 0 = lower Z b := by
    funext ω
    have hr (s : ℝ≥0) : x-b+Y.X s ω < 0 ↔ Z s ω < b := by
      rw [hY s ω]
      dsimp [Z]
      constructor <;> intro h <;> linarith
    simp only [lower,baseProcess,hr]
  rw [hUt,hLt] at hC
  exact hEq.trans hC
