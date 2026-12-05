-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.supGridSourceCDFLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:03:30.516724+00:00
-- url     : https://prove2.me/submissions/0ec17caa-26b6-48f2-8d89-fd7e8fc70ae1

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StorageV2_original_measurable_allpath_cadlag_version
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Theorems.hex_4c.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseReserveAndRuinJoint
import Theorems.hex_e0.hex_7d.Thm_Kyprianou_Ch08_StageB_orderedKilledOccupationConvergence
import Theorems.hex_33.hex_0a.Thm_Kyprianou_Ch08_StageB_sourceSupremumReflectionAndExitMeasurableVersionsV1
import Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch08_StageB_supImpulseDyadicPathConvergenceV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q x a y : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (N : ℕ) :
    let e := fun n : ℕ => supImpulseSpacing (n + N)
    let k := fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
    let I := fun n : ℕ => ∫⁻ t, k t * P {w | (t : WithTop ℝ≥0) <
      supImpulseRuin D.X x a (e n) w ∧ a - y ≤ supImpulseReserve D.X x a (e n) t w}
      ∂positiveTimeLebesgue
    (∀ n, I n < ⊤) →
    ((∫⁻ t, k t * P {w | (t : WithTop ℝ≥0) < reflectedSupExit D.X x a w ∧
      reflectAtSup D.X x t w ≤ y} ∂positiveTimeLebesgue) = ⨅ n : ℕ, I n) ∧ Antitone I := by
  classical
  intro e k I hFin
  have hkm : Measurable k :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul NNReal.continuous_coe.measurable))
  haveI : SFinite positiveTimeLebesgue := inferInstanceAs
    (SFinite (((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal))
  haveI : NullSingletonClass positiveTimeLebesgue :=
    positivePhysicalClockAtomlessAndFiniteRestriction.1
  obtain ⟨Y,T,hY,hT,hYeq⟩ :=
    sourceSupremumReflectionAndExitMeasurableVersionsV1 P D x a hx ha
  obtain ⟨Z,hZ,hZ0,hZc,hZeq⟩ :=
    Kyprianou.Ch08.StorageV2.original_measurable_allpath_cadlag_version P D.X D.levy
  let Tn (n : ℕ) := supImpulseRuin Z x a (e n)
  let V (p : ℝ≥0 × Ω) := a - Y p.1 p.2
  let Vn (n : ℕ) (p : ℝ≥0 × Ω) := supImpulseReserve Z x a (e n) p.1 p.2
  have hZr (w : Ω) (t : ℝ≥0) := (hZc w t).1
  have hZb (w : Ω) (t : ℝ≥0) :=
    Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => Z s w) (hZc w) t
  have hM (n : ℕ) : Measurable (Vn n) ∧ Measurable (Tn n) :=
    impulseReserveAndRuinJoint Z x a (e n) (pow_pos (by norm_num) _) hZ hZr hZb
  have hRae : ∀ᵐ w ∂P, (∀ t, Y t w = reflectAtSup Z x t w) ∧
      T w = reflectedSupExit Z x a w := by
    filter_upwards [hYeq,hZeq] with w hYw hZw
    have he (t : ℝ≥0) : reflectAtSup Z x t w = reflectAtSup D.X x t w := by
      simp only [reflectAtSup,runningSup,hZw]
    refine ⟨fun t => (hYw.1 t).trans (he t).symm, hYw.2.trans ?_⟩
    simp only [reflectedSupExit,tauPlus,he]
  have hpath : ∀ᵐ p ∂(positiveTimeLebesgue.prod P),
      Antitone (fun n => Tn n p.2) ∧ (∀ n, T p.2 ≤ Tn n p.2) ∧
      Tendsto (fun n => Tn n p.2) atTop (𝓝 (T p.2)) ∧
      Antitone (fun n => Vn n p) ∧ (∀ n, V p ≤ Vn n p) ∧
      Tendsto (fun n => Vn n p) atTop (𝓝 (V p)) := by
    have hp := (Measure.quasiMeasurePreserving_snd (μ := positiveTimeLebesgue) (ν := P)).ae hRae
    filter_upwards [hp] with p hp
    change (∀ t, Y t p.2 = reflectAtSup Z x t p.2) ∧ T p.2 = reflectedSupExit Z x a p.2 at hp
    obtain ⟨hA,hB⟩ := supImpulseDyadicPathConvergenceV1 Z p.2 x a hx N (congrFun hZ0 p.2)
      (hZr p.2) (hZb p.2)
    refine ⟨hA.1,?_,?_,(hB p.1).1,?_,?_⟩
    · rw [hp.2]; exact hA.2.1
    · rw [hp.2]; exact hA.2.2
    · change ∀ n, a - Y p.1 p.2 ≤ Vn n p
      rw [hp.1]; exact (hB p.1).2.1
    · change Tendsto (fun n => Vn n p) atTop (𝓝 (a - Y p.1 p.2))
      rw [hp.1]; exact (hB p.1).2.2
  let O (C : Ω → WithTop ℝ≥0) (R : ℝ≥0 × Ω → ℝ) :=
    ∫⁻ p, if (p.1 : WithTop ℝ≥0) < C p.2 ∧ a - y ≤ R p then k p.1 else 0
      ∂(positiveTimeLebesgue.prod P)
  have hTonelli (C : Ω → WithTop ℝ≥0) (R : ℝ≥0 × Ω → ℝ)
      (hC : Measurable C) (hR : Measurable R) :
      O C R = ∫⁻ t, k t * P {w | (t : WithTop ℝ≥0) < C w ∧ a - y ≤ R (t,w)}
        ∂positiveTimeLebesgue := by
    let B : Set (ℝ≥0 × Ω) := {p | (p.1 : WithTop ℝ≥0) < C p.2 ∧ a - y ≤ R p}
    have hB : MeasurableSet B :=
      (measurableSet_lt (WithTop.measurable_coe.comp measurable_fst)
        (hC.comp measurable_snd)).inter (measurableSet_le measurable_const hR)
    let f := B.indicator (fun p => k p.1)
    have hf : Measurable f := (hkm.comp measurable_fst).indicator hB
    have hfO : O C R = ∫⁻ p, f p ∂(positiveTimeLebesgue.prod P) := by
      apply lintegral_congr
      intro p
      change (if (p.1 : WithTop ℝ≥0) < C p.2 ∧ a - y ≤ R p then k p.1 else 0) = f p
      by_cases hp : (p.1 : WithTop ℝ≥0) < C p.2 ∧ a - y ≤ R p
      · rw [if_pos hp]
        exact (indicator_of_mem (show p ∈ B from hp) (fun v => k v.1)).symm
      · rw [if_neg hp]
        exact (indicator_of_notMem (show p ∉ B from hp) (fun v => k v.1)).symm
    rw [hfO, lintegral_prod _ hf.aemeasurable]
    apply lintegral_congr
    intro t
    let S := {w | (t : WithTop ℝ≥0) < C w ∧ a - y ≤ R (t,w)}
    have hS : MeasurableSet S := hB.preimage (measurable_const.prodMk measurable_id)
    have hsec : (∫⁻ w, f (t,w) ∂P) = ∫⁻ w, S.indicator (fun _ => k t) w ∂P := by
      apply lintegral_congr
      intro w
      change B.indicator (fun p => k p.1) (t,w) = S.indicator (fun _ => k t) w
      by_cases hw : (t : WithTop ℝ≥0) < C w ∧ a - y ≤ R (t,w)
      · rw [indicator_of_mem (show (t,w) ∈ B from hw),indicator_of_mem (show w ∈ S from hw)]
      · rw [indicator_of_notMem (show (t,w) ∉ B from hw),indicator_of_notMem (show w ∉ S from hw)]
    rw [hsec, lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
  have hOt : O T V =
      ∫⁻ t, k t * P {w | (t : WithTop ℝ≥0) < reflectedSupExit D.X x a w ∧
        reflectAtSup D.X x t w ≤ y} ∂positiveTimeLebesgue := by
    have hVm : Measurable V := measurable_const.sub hY
    rw [hTonelli T V hT hVm]
    apply lintegral_congr
    intro t
    apply congrArg (k t * ·)
    apply measure_congr
    filter_upwards [hYeq] with w hw
    change ((t : WithTop ℝ≥0) < T w ∧ a - y ≤ a - Y t w) =
      ((t : WithTop ℝ≥0) < reflectedSupExit D.X x a w ∧ reflectAtSup D.X x t w ≤ y)
    rw [hw.1 t,hw.2,sub_le_sub_iff_left]
  have hOn (n : ℕ) : O (Tn n) (Vn n) = I n := by
    rw [hTonelli (Tn n) (Vn n) (hM n).2 (hM n).1]
    apply lintegral_congr
    intro t
    apply congrArg (k t * ·)
    apply measure_congr
    filter_upwards [hZeq] with w hw
    change ((t : WithTop ℝ≥0) < supImpulseRuin Z x a (e n) w ∧
      a - y ≤ supImpulseReserve Z x a (e n) t w) =
      ((t : WithTop ℝ≥0) < supImpulseRuin D.X x a (e n) w ∧
        a - y ≤ supImpulseReserve D.X x a (e n) t w)
    simp only [supImpulseRuin, supImpulseReserve, supImpulsePayments, tauMinus, tauPlus, hw]
  have hfins (n : ℕ) : O (Tn n) (Vn n) < ⊤ := by rw [hOn n]; exact hFin n
  have h := orderedKilledOccupationConvergence P positiveTimeLebesgue k hkm (a-y) T Tn hT
    (fun n => (hM n).2) V Vn (fun n => (hM n).1) hpath hfins
  change O T V = ⨅ n : ℕ, O (Tn n) (Vn n) at h
  refine ⟨by simpa only [hOt,hOn] using h, ?_⟩
  intro i j hij
  rw [← hOn j, ← hOn i]
  apply lintegral_mono_ae
  filter_upwards [hpath] with p hp
  change (if (p.1 : WithTop ℝ≥0) < Tn j p.2 ∧ a - y ≤ Vn j p then k p.1 else 0) ≤
    (if (p.1 : WithTop ℝ≥0) < Tn i p.2 ∧ a - y ≤ Vn i p then k p.1 else 0)
  by_cases hj : (p.1 : WithTop ℝ≥0) < Tn j p.2 ∧ a - y ≤ Vn j p
  · have hi : (p.1 : WithTop ℝ≥0) < Tn i p.2 ∧ a - y ≤ Vn i p :=
      ⟨hj.1.trans_le (hp.1 hij), hj.2.trans (hp.2.2.2.1 hij)⟩
    rw [if_pos hj,if_pos hi]
  · rw [if_neg hj]
    exact bot_le
