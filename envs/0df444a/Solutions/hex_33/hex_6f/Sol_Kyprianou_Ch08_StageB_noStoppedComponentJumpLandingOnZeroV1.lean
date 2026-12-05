-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.noStoppedComponentJumpLandingOnZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:55:04.410315+00:00
-- url     : https://prove2.me/submissions/0586d873-1ce1-4efd-9bf9-c5bc48750727

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_41.hex_c9.Thm_Kyprianou_Ch08_StageB_actualMarkedClockSectionMeasurableV1
import Theorems.hex_d2.hex_f1.Thm_Kyprianou_Ch08_StageB_actualMarkedClockPredictableSetCompensationV1
import Theorems.hex_26.hex_db.Thm_Kyprianou_Ch08_StageB_originalReserveAndGenuineLeftLimitMeasurable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (X : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    [SFinite X.ν] (L : ℝ≥0 × Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (hL : Measurable[F.rightCont.predictable] L)
    (hτ : MeasurableSet[F.rightCont.predictable]
      {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2})
    (hDiag : (∫⁻ t, ∫⁻ w,
      if (t : WithTop ℝ≥0) ≤ τ w then X.ν {z : ℝ | L (t,w)+z=0} else 0 ∂P ∂positiveTimeLebesgue) = 0) :
    let Z := fun t w => X.X t w - Function.leftLim (fun u => X.X u w) t
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) ≤ τ w → Z t w ≠ 0 → L (t,w)+Z t w ≠ 0 := by
  intro Z
  let E : Set ((ℝ≥0 × Ω) × ℝ) := {p | (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2 ∧ L p.1+p.2=0}
  let N := fun w => (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t w ≠ 0}).map
    (fun t => (t, Z t w))
  let S := fun w => {p : ℝ≥0 × ℝ | ((p.1,w),p.2) ∈ E}
  have hE : MeasurableSet[F.rightCont.predictable.prod inferInstance] E :=
    (hτ.preimage measurable_fst).inter
      (measurableSet_eq_fun ((hL.comp measurable_fst).add measurable_snd) measurable_const)
  have hbase := AvramDividend.Classical.avram_p3_b_bvjump_original_predictable_le_product_space F
  have hLE : F.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ) ≤
      (inferInstance : MeasurableSpace ((ℝ≥0 × Ω) × ℝ)) := by
    change F.rightCont.predictable.comap Prod.fst ⊔ (inferInstance : MeasurableSpace ℝ).comap Prod.snd ≤ _
    exact sup_le_sup (MeasurableSpace.comap_mono hbase) le_rfl
  have hEm : MeasurableSet E := hLE _ hE
  have hM : Measurable (fun w => N w (S w)) := actualMarkedClockSectionMeasurableV1 X E hEm
  have hh : (∫⁻ w, N w (S w) ∂P) = 0 := by
    rw [actualMarkedClockPredictableSetCompensationV1 X E hE,← hDiag]
    apply lintegral_congr
    intro t
    apply lintegral_congr
    intro w
    by_cases hw : (t : WithTop ℝ≥0) ≤ τ w
    · simp only [E,mem_ofPred_eq,hw,true_and,if_pos]
    · rw [if_neg hw]
      have hEmpty : {z : ℝ | ((t,w),z) ∈ E} = ∅ := by
        ext z
        exact iff_false_intro (fun hz => hw hz.1)
      rw [hEmpty, measure_empty]
  have hNZ := (lintegral_eq_zero_iff hM).mp hh
  obtain ⟨hX,hLX⟩ := originalReserveAndGenuineLeftLimitMeasurable X
  have hJ : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2) :=
    hX.sub (hLX.mono hbase le_rfl)
  filter_upwards [hNZ] with w hw
  intro t ht htτ hz he
  change N w (S w) = 0 at hw
  have hS : MeasurableSet (S w) :=
    hEm.preimage ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hMap : Measurable (fun t : ℝ≥0 => (t,Z t w)) :=
    measurable_id.prodMk (hJ.comp (measurable_id.prodMk measurable_const))
  change (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t w ≠ 0}).map (fun t => (t,Z t w)) (S w) = 0 at hw
  rw [Measure.map_apply hMap hS,Measure.restrict_apply (hS.preimage hMap)] at hw
  have hp : (t,Z t w) ∈ S w := ⟨htτ,he⟩
  have hs : ({t} : Set ℝ≥0) ⊆ (fun u => (u,Z u w)) ⁻¹' S w ∩ {u | 0 < u ∧ Z u w ≠ 0} := by
    intro u hu
    have hu' : u = t := hu
    subst u
    exact ⟨hp,ht,hz⟩
  have hbad := measure_mono (μ := Measure.count) hs
  rw [Measure.count_singleton,hw] at hbad
  exact (not_le_of_gt zero_lt_one) hbad
