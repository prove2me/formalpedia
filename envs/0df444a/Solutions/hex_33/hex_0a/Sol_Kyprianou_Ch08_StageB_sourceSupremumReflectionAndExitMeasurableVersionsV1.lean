-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceSupremumReflectionAndExitMeasurableVersionsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:59:39.082301+00:00
-- url     : https://prove2.me/submissions/66a14ad8-d0b1-4c27-b5f0-abf4918aa123

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StorageV2_original_measurable_allpath_cadlag_version
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_f3.hex_dc.Thm_Kyprianou_Ch08_StageB_aemeasurableReflectedInfStrictClockV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology Pointwise Classical
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    ∃ Y : ℝ≥0 → Ω → ℝ, ∃ τ : Ω → WithTop ℝ≥0,
      Measurable (Function.uncurry Y) ∧ Measurable τ ∧
      ∀ᵐ w ∂P, (∀ t, Y t w = reflectAtSup D.X x t w) ∧ τ w = reflectedSupExit D.X x a w := by
  classical
  have hDual (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) :
      reflectAtInf (fun s u => -X s u) x t w = reflectAtSup X x t w := by
    unfold reflectAtInf reflectAtSup runningInf runningSup
    have he : {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = -X s w} =
        -{z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s w} := by
      ext z
      change (∃ s : ℝ≥0, s ≤ t ∧ z = -X s w) ↔ (∃ s : ℝ≥0, s ≤ t ∧ -z = X s w)
      constructor <;> rintro ⟨s,hs,he⟩ <;> refine ⟨s,hs,?_⟩ <;> linarith
    rw [he,Real.sInf_neg, min_neg_neg, max_comm _ x]
    ring
  obtain ⟨Z,hZm,_,hZc,hZe⟩ :=
    Kyprianou.Ch08.StorageV2.original_measurable_allpath_cadlag_version P D.X D.levy
  let V := fun (t : ℝ≥0) (w : Ω) => -Z t w
  have hVc (w : Ω) : IsCadlag (fun t => V t w) := by
    intro t
    obtain ⟨l,hl⟩ := (hZc w t).2
    exact ⟨(hZc w t).1.neg,⟨-l,hl.neg⟩⟩
  have hVb (w : Ω) (t : ℝ≥0) : BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = V s w} := by
    obtain ⟨K,hK⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => Z s w) (hZc w) t
    refine ⟨-K,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact neg_le_neg (hK ⟨s,hs,rfl⟩)
  let d := TopologicalSpace.denseSeq ℝ≥0
  obtain ⟨R,hRm,hR⟩ := borelInfimumReflectedStateFromDenseSamplesV1 d
    (TopologicalSpace.denseRange_denseSeq _) x hx
  let Y := fun t w => R (t,fun k => V (d k) w)
  have hYm : Measurable (Function.uncurry Y) :=
    hRm.comp (measurable_fst.prodMk ((measurable_pi_lambda _ fun k => (hZm (d k)).neg).comp measurable_snd))
  have hYeq (t : ℝ≥0) (w : Ω) : Y t w = reflectAtSup Z x t w :=
    (hR (fun s => V s w) (fun s => (hVc w s).1) (hVb w) t).trans (hDual Z t w)
  have ht := aemeasurableReflectedInfStrictClockV1 P V (Eventually.of_forall hVc)
    (fun t => ((hZm t).neg).aemeasurable) x a ha
  let τ := ht.mk (reflectedInfExit V x a)
  refine ⟨Y,τ,hYm,ht.measurable_mk,?_⟩
  filter_upwards [hZe,ht.ae_eq_mk] with w hw htw
  have hPath (t : ℝ≥0) : reflectAtSup Z x t w = reflectAtSup D.X x t w := by
    simp only [reflectAtSup,runningSup,hw]
  have hEq (t : ℝ≥0) : reflectAtInf V x t w = reflectAtSup D.X x t w :=
    (hDual Z t w).trans (hPath t)
  refine ⟨fun t => (hYeq t w).trans (hPath t),htw.symm.trans ?_⟩
  simp only [reflectedInfExit,reflectedSupExit,tauPlus,hEq]
