-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalBandDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:28:19.300595+00:00
-- url     : https://prove2.me/submissions/4d3228c1-19c0-4516-a66e-abf86d8a27e3

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3c.hex_3d.Thm_RefractedLevy2010_Bridges_classicalSourceModelBridge
import Theorems.hex_ff.hex_36.Thm_RefractedLevy2010_Bridges_occupationTimeFirst
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_72.hex_6c.Thm_Kyprianou_Ch08_StageB_p2m87_interval_occupation_set_identity
import Theorems.hex_c1.hex_e8.Thm_Kyprianou_Ch08_StageB_source_killed_interval_density_nonnegative_all_q
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
noncomputable section

private theorem upperEq {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    (upper U a ω : WithTop ℝ≥0) = tauPlus U a ω := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht0, rfl, ht⟩
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht0,ht⟩)
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    exact sInf_le ⟨t,ht.1,rfl,ht.2⟩

private theorem lowerEq {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    (lower U a ω : WithTop ℝ≥0) = tauMinus U a ω := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht0, rfl, ht⟩
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht0,ht⟩)
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    exact sInf_le ⟨t,ht.1,rfl,ht.2⟩

private theorem scaleMeasurable (f : ℝ → ℝ) (h0 : ∀ x < 0, f x = 0)
    (hc : ContinuousOn f (Ici 0)) : Measurable f := by
  have ht : Continuous (fun x : ℝ => f (max 0 x)) :=
    hc.comp_continuous (continuous_const.max continuous_id) (fun x => mem_Ici.mpr (le_max_left _ x))
  have he : f = fun x => if 0 ≤ x then f (max 0 x) else 0 := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [hx,max_eq_right hx]
    · simp [hx,h0 x (lt_of_not_ge hx)]
  rw [he]
  exact ht.measurable.ite measurableSet_Ici measurable_const

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) :
    ∀ x ∈ Icc 0 a, let U := baseProcess X x
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
        (baseDensity W a x) := by
  classical
  letI := X.isProbability
  obtain ⟨S,mS,Q,hQprob,D,ψ,J,A,hJ,hQ,hJX,hDjoint,hDright,hψ,hA,hWq⟩ :=
    RefractedLevy2010.Bridges.classicalSourceModelBridge X hX q hq W hW
  letI : MeasurableSpace S := mS
  letI := hQprob
  intro x hx
  let U := baseProcess X x
  have hWm : Measurable W := scaleMeasurable W hW.1 hW.2.2.1
  have hdens : Measurable (killedIntervalDensity W a x) := by
    exact ((measurable_const.mul (hWm.comp (measurable_const.sub measurable_id))).div_const _).sub
      (hWm.comp (measurable_const.sub measurable_id))
  have hdensEq : baseDensity W a x = (Icc 0 a).indicator (killedIntervalDensity W a x) := by
    funext y
    by_cases hy : (0 : ℝ) ≤ y ∧ y ≤ a <;> simp [baseDensity,killedIntervalDensity,hy]
  rw [show (let U := baseProcess X x
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) (baseDensity W a x)) =
        HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) (baseDensity W a x) from rfl]
  refine ⟨hdensEq ▸ hdens.indicator measurableSet_Icc,Eventually.of_forall fun y => ?_,?_⟩
  · rw [hdensEq]
    by_cases hy : y ∈ Icc (0 : ℝ) a
    · rw [indicator_of_mem hy,← hWq]
      exact source_killed_interval_density_nonnegative_all_q S Q D ψ hψ A hA q x a y hq ha hx.1 hx.2 hy
    · rw [indicator_of_notMem hy]
  intro B hB
  have hU : Measurable (Function.uncurry U) :=
    measurable_const.add (rightContinuous_measurable_sections_joint_evaluation X.X
      (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont)
  have hSource := p2m87_interval_occupation_set_identity S Q D ψ A hψ hA q a x hq ha hx.1 hx.2 B hB
  rw [hWq] at hSource
  have he (t : ℝ≥0) (ω : Ω) : shifted D.X x t (J ω) = U t ω := by
    simp [shifted,U,baseProcess,hJX]
  have hu (ω : Ω) : tauPlus (shifted D.X x) a (J ω) = upper U a ω := by
    rw [← upperEq]
    simp [upper,he] <;> rfl
  have hl (ω : Ω) : tauMinus (shifted D.X x) 0 (J ω) = lower U 0 ω := by
    rw [← lowerEq]
    simp [lower,he] <;> rfl
  have hVt (z : ℝ≥0) : Measurable (shifted D.X x z) :=
    measurable_const.add (hDjoint.comp (measurable_const.prodMk measurable_id))
  have hVr (w : S) (z : ℝ≥0) :
      ContinuousWithinAt (fun s => shifted D.X x s w) (Ici z) z :=
    continuousWithinAt_const.add (hDright w z)
  obtain ⟨hVup,_⟩ := strict_passage_extended_clocks_measurable (shifted D.X x) a hVt hVr
  obtain ⟨_,hVdn⟩ := strict_passage_extended_clocks_measurable (shifted D.X x) 0 hVt hVr
  have hUu : Measurable (upper U a) := by
    rw [show upper U a = (fun w => tauPlus (shifted D.X x) a (J w)) from funext (fun w => (hu w).symm)]
    exact hVup.comp hJ
  have hUd : Measurable (lower U 0) := by
    rw [show lower U 0 = (fun w => tauMinus (shifted D.X x) 0 (J w)) from funext (fun w => (hl w).symm)]
    exact hVdn.comp hJ
  rw [RefractedLevy2010.Bridges.occupationTimeFirst P U hU q _ (hUd.min hUu) B hB]
  have hprob (t : ℝ≥0) :
      Q {w | (t : WithTop ℝ≥0) < min (tauMinus (shifted D.X x) 0 w)
        (tauPlus (shifted D.X x) a w) ∧ shifted D.X x t w ∈ B} =
      P {ω | (t : ℝ≥0∞) < min (lower U 0 ω) (upper U a ω) ∧ U t ω ∈ B} := by
    let G : Set S := {w | (t : WithTop ℝ≥0) < min (tauMinus (shifted D.X x) 0 w)
      (tauPlus (shifted D.X x) a w) ∧ shifted D.X x t w ∈ B}
    have hpre : J ⁻¹' G =
        {ω | (t : ℝ≥0∞) < min (lower U 0 ω) (upper U a ω) ∧ U t ω ∈ B} := by
      ext ω
      simp only [G,mem_preimage,mem_ofPred_eq,hu,hl,he]
      rfl
    have hm : MeasurableSet G :=
      (measurableSet_lt measurable_const (hVdn.min hVup)).inter (hB.preimage (hVt t))
    change Q G = _
    rw [hQ,Measure.map_apply hJ hm,hpre]
  simp_rw [hprob] at hSource
  rw [← hSource,withDensity_apply _ hB,Measure.restrict_restrict hB]
  rw [hdensEq]
  rw [inter_comm B,← Measure.restrict_restrict measurableSet_Icc,← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ Icc (0 : ℝ) a
  · simp [indicator_of_mem hy]
  · simp [indicator_of_notMem hy]
