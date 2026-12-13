-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedLawFromCommonDriver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:28.112911+00:00
-- url     : https://prove2.me/submissions/8aa89c4a-f5dc-483c-bc0e-0d826dc26412

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d3.hex_40.Thm_RefractedLevy2010_Bridges_measurableHardFeedbackReadback
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

universe u

theorem solution {Ω Ω' : Type u} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {𝓕 : Filtration ℝ≥0 mΩ} {𝓖 : Filtration ℝ≥0 mΩ'}
    (X : SpectrallyNegativeLevy P 𝓕) (Y : SpectrallyNegativeLevy Q 𝓖)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (V : ℝ≥0 → Ω' → ℝ)
    (hU : IsSolution X δ b x U) (hV : IsSolution Y δ b x V)
    (hEq : IdentDistrib (fun ω t => X.X t ω) (fun ω t => Y.X t ω) P Q) :
    IdentDistrib (fun ω t => U t ω) (fun ω t => V t ω) P Q := by
  let S : Set (ℝ≥0 → ℝ) := {z | ∀ t, ContinuousWithinAt z (Ici t) t}
  let A (ω : Ω) : S := ⟨fun t => X.X t ω,X.rightCont ω⟩
  let B (ω : Ω') : S := ⟨fun t => Y.X t ω,Y.rightCont ω⟩
  have hAm : Measurable A :=
    (measurable_pi_lambda _ fun t => (X.adapted t).mono (𝓕.le t) le_rfl).subtype_mk
  have hBm : Measurable B :=
    (measurable_pi_lambda _ fun t => (Y.adapted t).mono (𝓖.le t) le_rfl).subtype_mk
  have hCommon : IdentDistrib A B P Q := by
    refine ⟨hAm.aemeasurable,hBm.aemeasurable,?_⟩
    ext s hs
    obtain ⟨s',hs',rfl⟩ := hs
    rw [Measure.map_apply hAm (measurable_subtype_coe hs'),
      Measure.map_apply hBm (measurable_subtype_coe hs'),← preimage_comp,← preimage_comp]
    change P ((fun ω t => X.X t ω) ⁻¹' s') = Q ((fun ω t => Y.X t ω) ⁻¹' s')
    simpa only [Measure.map_apply_of_aemeasurable hEq.aemeasurable_fst hs',
      Measure.map_apply_of_aemeasurable hEq.aemeasurable_snd hs'] using congrFun
        (congrArg (fun μ : Measure (ℝ≥0 → ℝ) => fun s => μ s) hEq.map_eq) s'
  let e (t : ℝ≥0) (z : S) := z.1 t
  have he := rightContinuous_measurable_sections_joint_evaluation e
    (fun t => (measurable_pi_apply t).comp measurable_subtype_coe) (fun z => z.2)
  let F (t : ℝ) (z : S) := x+e t.toNNReal z
  have hF : Measurable (Function.uncurry F) :=
    measurable_const.add (he.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨L,hLm,hL⟩ := Bridges.measurableHardFeedbackReadback F hF δ b hδ
  let J (z : S) (t : ℝ≥0) := L t z
  have hJ : Measurable J := measurable_pi_lambda _ fun t =>
    hLm.comp (measurable_const.prodMk measurable_id)
  have readback {Γ : Type u} [mΓ : MeasurableSpace Γ] {M : Measure Γ}
      {Φ : Filtration ℝ≥0 mΓ} (D : SpectrallyNegativeLevy M Φ) (Z : ℝ≥0 → Γ → ℝ)
      (hZ : IsSolution D δ b x Z) :
      (fun ω t => Z t ω) =ᵐ[M] J ∘ (fun ω => (⟨fun t => D.X t ω,D.rightCont ω⟩ : S)) := by
    filter_upwards [hZ.2.2] with ω hω
    funext t
    let Zr (s : ℝ) := Z s.toNNReal ω
    have hZm : Measurable Zr := hZ.2.1.1.comp (measurable_real_toNNReal.prodMk measurable_const)
    have hh (s : ℝ) (hs : 0 ≤ s) : Zr s = F s ⟨fun t => D.X t ω,D.rightCont ω⟩ -
        δ * ∫ r in (0 : ℝ)..s, if b < Zr r then (1 : ℝ) else 0 := by
      simpa only [Zr,F,e,Real.coe_toNNReal _ hs] using hω s.toNNReal
    simpa only [Function.comp_apply,J,Zr,Real.toNNReal_coe] using
      hL ⟨fun t => D.X t ω,D.rightCont ω⟩ Zr hZm hh (t : ℝ) t.coe_nonneg
  have eU : (fun ω t => U t ω) =ᵐ[P] J ∘ A := readback X U hU
  have eV : (fun ω t => V t ω) =ᵐ[Q] J ∘ B := readback Y V hV
  have hJId := hCommon.comp hJ
  refine ⟨hJId.aemeasurable_fst.congr eU.symm,hJId.aemeasurable_snd.congr eV.symm,?_⟩
  exact (Measure.map_congr eU).trans (hJId.map_eq.trans (Measure.map_congr eV).symm)
