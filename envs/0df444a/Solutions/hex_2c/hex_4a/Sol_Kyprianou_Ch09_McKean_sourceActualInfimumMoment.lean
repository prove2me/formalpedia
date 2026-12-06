-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.sourceActualInfimumMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:52:10.421649+00:00
-- url     : https://prove2.me/submissions/7066b297-b5c5-470a-9b0f-aa1b5a6cb7d8

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_e7.hex_c7.Thm_Kyprianou_Ch09_McKean_mckeanPathHorizonGeometry
import Theorems.hex_6d.hex_8a.Thm_Kyprianou_Ch09_McKean_aeIndependentProductMap
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

/-- The measurable genuine-horizon path observable computes the original
killed-infimum moment, without replacing the given clock on any unnoticed
positive-measure set. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q : ℝ) (hX : SourceModel P X F) (he : AEMeasurable e ν)
    (hDomain : McKeanDomain P ν X q e)
    (J : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ)
    (hJM : Measurable J)
    (hJS : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = f t}) →
      ∀ R : WithTop ℝ≥0, BddBelow (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R}) →
      J (f,R) = sInf (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R})) :
    let M := ν.map e
    let Z := fun p : Ω × WithTop ℝ≥0 => J ((fun t => X t p.1),p.2)
    let H := fun p : Ω × E => (p.1,e p.2)
    (P.prod ν).map H = P.prod M ∧ Measurable Z ∧
      (∀ᵐ p ∂P.prod M, Z p = pathInfAt X p.2 p.1 ∧ Z p ≤ 0) ∧
      (∀ᵐ p ∂P.prod ν, Z (H p) = pathInfAt X (e p.2) p.1) ∧
      (∫ p, Real.exp (Z p) ∂P.prod M) = killedInfimumMoment P ν X e := by
  intro M Z H
  have hR := Kyprianou.Ch09.McKean.mckeanPathHorizonGeometry P ν F X e q hX he hDomain
  have hYm : Measurable (fun w t => X t w) := by
    apply measurable_pi_lambda
    intro t
    have hXt : Measurable[F t] (X t) := by
      apply Measurable.of_comap_le
      rw [hX.2.1 t]
      apply le_sup_of_le_left
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    exact hXt.mono (F.le t) le_rfl
  have hZm : Measurable Z := hJM.comp ((hYm.comp measurable_fst).prodMk measurable_snd)
  have hMap : (P.prod ν).map H = P.prod M := by
    simpa only [H, M, id_eq, Measure.map_id] using Kyprianou.Ch09.McKean.aeIndependentProductMap
      P ν id e measurable_id.aemeasurable he
  have hH : AEMeasurable H (P.prod ν) := measurable_fst.aemeasurable.prodMk he.comp_snd
  have hPoint : ∀ᵐ p ∂P.prod M, Z p = pathInfAt X p.2 p.1 ∧ Z p ≤ 0 := by
    filter_upwards [hR] with p hp
    have hJ := hJS _ hp.1 hp.2.1 hp.2.2.1 _ hp.2.2.2.2
    refine ⟨hJ,?_⟩
    change J ((fun t => X t p.1),p.2) ≤ 0
    rw [hJ, ← hp.1]
    exact csInf_le hp.2.2.2.2 ⟨0,show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ p.2 from bot_le,rfl⟩
  have hRaw : ∀ᵐ p ∂P.prod ν, Z (H p) = pathInfAt X (e p.2) p.1 :=
    ae_of_ae_map hH (hMap ▸ hPoint |>.mono fun _ hp => hp.1)
  refine ⟨hMap,hZm,hPoint,hRaw,?_⟩
  unfold killedInfimumMoment
  rw [← hMap]
  have hMapInt := integral_map hH (Real.continuous_exp.measurable.comp hZm).aestronglyMeasurable
  change (∫ p, Real.exp (Z p) ∂(P.prod ν).map H) =
    (∫ p, Real.exp (Z (H p)) ∂P.prod ν) at hMapInt
  rw [hMapInt]
  exact integral_congr_ae (hRaw.mono fun _ hp => congrArg Real.exp hp)
