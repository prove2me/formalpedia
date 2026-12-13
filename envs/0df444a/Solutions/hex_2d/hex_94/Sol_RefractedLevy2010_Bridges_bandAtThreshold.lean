-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bandAtThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:03:20.904905+00:00
-- url     : https://prove2.me/submissions/db234d8f-2525-4433-80fc-09c10ded6242

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3f.hex_5a.Thm_RefractedLevy2010_Bridges_classicalBandDensity
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_bc.hex_2f.Thm_RefractedLevy2010_Bridges_upperAtThresholdBandClocks
import Theorems.hex_63.hex_e5.Thm_RefractedLevy2010_Bridges_kernelAtUpperThreshold

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ x a q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ a x U) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) (bandDensity W V δ a a x) := by
  let Y := baseProcess X x
  let S (ω : Ω) := min (lower U 0 ω) (upper U a ω)
  let T (ω : Ω) := min (lower Y 0 ω) (upper Y a ω)
  have hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  have hD := Bridges.classicalBandDensity X hX q hq W hW a ha x ⟨hx,hxa⟩
  have hO (B : Set ℝ) : occupation P U q S B = occupation P Y q T B := by
    unfold occupation
    apply lintegral_congr_ae
    filter_upwards [Bridges.upperAtThresholdBandClocks X δ a x hδ.1.le U hU] with ω ⟨hu,hst,huval⟩
    change S ω = T ω at hst
    rw [hst]
    apply lintegral_congr
    intro t
    by_cases ht : ENNReal.ofReal t < T ω
    · have hle : (t.toNNReal : ℝ≥0∞) ≤ upper U a ω :=
        (ht.le.trans (min_le_right _ _)).trans hu.symm.le
      have he := huval t.toNNReal hle
      simp [Y,he,ht]
    · simp [ht]
  let d := baseDensity W a x
  let e := bandDensity W V δ a a x
  have hEq : d =ᵐ[volume] e := by
    have hn : ∀ᵐ y : ℝ ∂volume, y ≠ a := by
      apply ae_iff.mpr
      have he : {y : ℝ | ¬ y ≠ a} = {a} := by ext y; simp
      rw [he]; exact measure_singleton _
    filter_upwards [hn] with y hy
    by_cases hs : 0 ≤ y ∧ y ≤ a
    · have hya : y < a := lt_of_le_of_ne hs.2 hy
      have hKx := (Bridges.kernelAtUpperThreshold W V δ a x y hxa hV.1).2 hya
      have hKa := (Bridges.kernelAtUpperThreshold W V δ a a y le_rfl hV.1).2 hya
      have hwx := (Bridges.kernelAtUpperThreshold W V δ a x 0 hxa hV.1).1
      have hwa := (Bridges.kernelAtUpperThreshold W V δ a a 0 le_rfl hV.1).1
      simp only [d,e,baseDensity,bandDensity,if_pos hs,hKx,hKa,hwx,hwa,sub_zero]
      ring
    · simp [d,e,baseDensity,bandDensity,hs]
  have heM : Measurable e := by
    have hWm : Measurable W := (Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1).1
    have hVm : Measurable V := (Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).1
    have hm (m : ℝ) (hm : m ≤ a) : Measurable (kernel W V δ a m) := by
      have he : kernel W V δ a m = fun y => if a ≤ y then V (m-y) else W (m-y) := by
        funext y
        by_cases hy : a ≤ y
        · simp [kernel,hy]
        · rw [if_neg hy,(Bridges.kernelAtUpperThreshold W V δ a m y hm hV.1).2 (lt_of_not_ge hy)]
      rw [he]
      exact ((hVm.comp (measurable_const.sub measurable_id)).ite measurableSet_Ici
        (hWm.comp (measurable_const.sub measurable_id)))
    exact (((hm a le_rfl).const_mul _).sub (hm x hxa)).ite measurableSet_Icc measurable_const
  refine ⟨heM,?_,?_⟩
  · filter_upwards [hEq,hD.2.1] with y he hn
    change 0 ≤ e y
    rwa [← he]
  · intro B hB
    rw [hO B,hD.2.2 B hB]
    apply lintegral_congr_ae
    have HH : d =ᵐ[volume.restrict B] e := ae_mono Measure.restrict_le_self hEq
    exact HH.mono (fun _ H => congrArg ENNReal.ofReal H)
