-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperExitAtThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:08:41.562769+00:00
-- url     : https://prove2.me/submissions/beee3ecf-aafe-4f85-b9df-64ad85aa5549

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_a7.hex_18.Thm_RefractedLevy2010_Bridges_upperAtRefractionThreshold
import Theorems.hex_0d.hex_92.Thm_RefractedLevy2010_Bridges_lowerBeforeRefractionThreshold
import Theorems.hex_bf.hex_43.Thm_RefractedLevy2010_Bridges_distinctPassageNoFiniteTie
import Theorems.hex_e8.hex_a7.Thm_RefractedLevy2010_Bridges_classicalUpperExitExact
import Theorems.hex_63.hex_e5.Thm_RefractedLevy2010_Bridges_kernelAtUpperThreshold

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q a x : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ a x U) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ a x 0 / w W V δ a a 0 := by
  let Y := baseProcess X x
  have hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  have hwx := (Bridges.kernelAtUpperThreshold W V δ a x 0 hxa hV.1).1
  have hwa := (Bridges.kernelAtUpperThreshold W V δ a a 0 le_rfl hV.1).1
  rw [hwx,hwa,sub_zero,sub_zero,← Bridges.classicalUpperExitExact X hX q hq W hW a ha x hxa]
  unfold exitValue
  apply integral_congr_ae
  filter_upwards [hU.2.2,Bridges.upperAtRefractionThreshold X δ a x hδ.1.le U hU,
    Bridges.lowerBeforeRefractionThreshold X δ a x 0 hδ.1.le U hU] with ω he hu hl
  change upper U a ω = upper Y a ω at hu
  change (lower U 0 ω < upper U a ω ↔ lower Y 0 ω < upper Y a ω) at hl
  have hU0 : U 0 ω = x := by simpa [X.X_zero ω] using he 0
  have hY0 : Y 0 ω = x := by simp [Y,baseProcess,X.X_zero ω]
  have hTU := Bridges.distinctPassageNoFiniteTie U ω (hU.2.1.2.1 ω) a 0
    (hU0.symm ▸ hx) (hU0.symm ▸ hxa) ha
  have hTY := Bridges.distinctPassageNoFiniteTie Y ω
    (fun t => continuousWithinAt_const.add (X.rightCont ω t)) a 0
    (hY0.symm ▸ hx) (hY0.symm ▸ hxa) ha
  have hUple : upper U a ω < lower U 0 ω ↔ upper Y a ω < lower Y 0 ω := by
    constructor
    · intro H
      rcases lt_trichotomy (lower Y 0 ω) (upper Y a ω) with H'|H'|H'
      · exact False.elim (H.not_gt (hl.mpr H'))
      · have HF : upper U a ω < ⊤ := H.trans_le le_top
        exact False.elim (HF.ne (hu.trans (hTY H')))
      · exact H'
    · intro H
      rcases lt_trichotomy (lower U 0 ω) (upper U a ω) with H'|H'|H'
      · exact False.elim (H.not_gt (hl.mp H'))
      · have HF : upper Y a ω < ⊤ := H.trans_le le_top
        exact False.elim (HF.ne (hu.symm.trans (hTU H')))
      · exact H'
  split
  · rename_i h
    split
    · rw [hu]
    · rename_i H
      exact False.elim (H ⟨hUple.mp h.1,hu ▸ h.2⟩)
  · rename_i h
    split
    · rename_i H
      exact False.elim (h ⟨hUple.mpr H.1,hu.symm ▸ H.2⟩)
    · rfl
