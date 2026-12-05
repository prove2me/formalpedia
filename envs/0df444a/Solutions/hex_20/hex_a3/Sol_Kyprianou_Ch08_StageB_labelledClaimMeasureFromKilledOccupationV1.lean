-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.labelledClaimMeasureFromKilledOccupationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:57:14.673574+00:00
-- url     : https://prove2.me/submissions/b4f74d00-80b1-45fd-af8f-a69e198343d8

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Theorems.hex_ab.hex_f2.Thm_Kyprianou_Ch08_StageB_strictKilledOccupationIntegratesInclusiveLeftLimit
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space
import Theorems.hex_26.hex_db.Thm_Kyprianou_Ch08_StageB_originalReserveAndGenuineLeftLimitMeasurable
import Theorems.hex_83.hex_9a.Thm_Kyprianou_Ch08_StageB_independentAvramComponentsNoCommonPositiveJumpV1
import Theorems.hex_41.hex_c9.Thm_Kyprianou_Ch08_StageB_actualMarkedClockSectionMeasurableV1
import Theorems.hex_d2.hex_f1.Thm_Kyprianou_Ch08_StageB_actualMarkedClockPredictableSetCompensationV1
import Theorems.hex_33.hex_6f.Thm_Kyprianou_Ch08_StageB_noStoppedComponentJumpLandingOnZeroV1
import Theorems.hex_73.hex_c4.Thm_Kyprianou_Ch08_StageB_competingAvramReservePredictableDataV1
import Theorems.hex_2e.hex_e4.Thm_Kyprianou_Ch08_StageB_componentZeroLandingAndClaimIntensityV1
import Theorems.hex_dc.hex_ed.Thm_Kyprianou_Ch08_StageB_fullHorizonCompetingRuinClaimEqualsStoppedMarkCountV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open AvramDividend.Classical MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (n : ℕ) (B : Fin n → SpectrallyNegativeLevy P F)
    (hI : iIndepFun (fun i w t => (B i).X t w) P)
    (i : Fin n) [SFinite (B i).ν] (x : ℝ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) :
    let C : CompetingRiskPathData Ω n := ⟨fun t w => ∑ j, (B j).X t w, fun j => (B j).X, fun _ _ => rfl⟩
    let U := ((volume : Measure ℝ).restrict (Ici 0)).withDensity ρ
    IsHalflineKilledResolvent P (shifted C.total x) 0 U →
    P {w | ComponentClaimPrePost n C i x A w} =
      ∫⁻ y in Ici (0 : ℝ), ρ y * (B i).ν {z : ℝ | (y,y+z) ∈ A ∧ y+z<0} ∂volume := by
  classical
  intro C U hU
  let Y := shifted C.total x
  let L : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim (fun t => Y t p.2) p.1
  let τ := tauMinus Y 0
  let Z := fun t w => (B i).X t w - Function.leftLim (fun u => (B i).X u w) t
  let N := fun w => (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t w ≠ 0}).map
    (fun t => (t, Z t w))
  let E : Set ((ℝ≥0 × Ω) × ℝ) :=
    {p | (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2 ∧ L p.1+p.2<0 ∧ (L p.1,L p.1+p.2) ∈ A}
  let S := fun w => {p : ℝ≥0 × ℝ | ((p.1,w),p.2) ∈ E}
  have hCad (w : Ω) (j : Fin n) : ProbabilityTheory.IsCadlag (fun t => C.component j t w) := by
    intro t
    refine ⟨(B j).rightCont w t,?_⟩
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
    · have hz : Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun s => not_lt_of_ge (zero_le : 0 ≤ s))
      exact ⟨(B j).X 0 w,by simp [hz]⟩
    · exact (B j).leftLim w t ht
  obtain ⟨hYm,hLP,hτm,hτP,hCount,hLeft⟩ := competingAvramReservePredictableDataV1 n B x
  have hbase := AvramDividend.Classical.avram_p3_b_bvjump_original_predictable_le_product_space F
  have hLm : Measurable L := (show Measurable[F.rightCont.predictable] L from hLP).mono hbase le_rfl
  obtain ⟨hBi,hBL⟩ := originalReserveAndGenuineLeftLimitMeasurable (B i)
  have hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2) := hBi.sub (hBL.mono hbase le_rfl)
  have hOcc (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
      (∫⁻ y, G y ∂U) = ∫⁻ t, ∫⁻ w,
        if (t : WithTop ℝ≥0) ≤ τ w then G (L (t,w)) else 0 ∂P ∂positiveTimeLebesgue := by
    haveI : SFinite positiveTimeLebesgue := inferInstanceAs
      (SFinite (((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal))
    haveI : NullSingletonClass positiveTimeLebesgue :=
      positivePhysicalClockAtomlessAndFiniteRestriction.1
    have hU' (J : Set ℝ) (hJ : MeasurableSet J) :
        U J = ∫⁻ t, (1 : ℝ≥0∞) * P {w | (t : WithTop ℝ≥0) < τ w ∧ Y t w ∈ J} ∂positiveTimeLebesgue := by
      simpa only [neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one] using hU.2 J hJ
    simpa only [one_mul] using strictKilledOccupationIntegratesInclusiveLeftLimit
      positiveTimeLebesgue P (fun _ => 1) measurable_const
      (fun p => Y p.1 p.2) L hYm hLm τ hτm hCount hLeft U hU' G hG
  obtain ⟨k₀,k,hzero,hkernel⟩ := componentZeroLandingAndClaimIntensityV1 (B i).ν A hA ρ hρ
  have hDiag : (∫⁻ t, ∫⁻ w, if (t : WithTop ℝ≥0) ≤ τ w
      then (B i).ν {z : ℝ | L (t,w)+z=0} else 0 ∂P ∂positiveTimeLebesgue) = 0 :=
    (hOcc _ k₀).symm.trans hzero
  have hNoZ := noStoppedComponentJumpLandingOnZeroV1 (B i) L τ hLP hτP hDiag
  have hNoColl := independentAvramComponentsNoCommonPositiveJumpV1 P n B hI
  have hE : MeasurableSet[F.rightCont.predictable.prod inferInstance] E := by
    have hl : Measurable[F.rightCont.predictable.prod inferInstance] (fun p : (ℝ≥0 × Ω) × ℝ => L p.1) :=
      (show Measurable[F.rightCont.predictable] L from hLP).comp measurable_fst
    have hu : Measurable[F.rightCont.predictable.prod inferInstance] (fun p : (ℝ≥0 × Ω) × ℝ => L p.1+p.2) :=
      hl.add measurable_snd
    exact (hτP.preimage measurable_fst).inter
      ((measurableSet_lt hu measurable_const).inter (hA.preimage (hl.prodMk hu)))
  have hLE : F.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ) ≤
      (inferInstance : MeasurableSpace ((ℝ≥0 × Ω) × ℝ)) := by
    change F.rightCont.predictable.comap Prod.fst ⊔ (inferInstance : MeasurableSpace ℝ).comap Prod.snd ≤ _
    exact sup_le_sup (MeasurableSpace.comap_mono hbase) le_rfl
  have hNm : Measurable (fun w => N w (S w)) :=
    actualMarkedClockSectionMeasurableV1 (B i) E (hLE _ hE)
  have hNae : ∀ᵐ w ∂P, N w (S w) =
      if ComponentClaimPrePost n C i x A w then 1 else 0 := by
    filter_upwards [hNoZ,hNoColl] with w hz hi
    exact fullHorizonCompetingRuinClaimEqualsStoppedMarkCountV1 n C i x A hA w (hCad w)
      (hLm.comp (measurable_id.prodMk measurable_const))
      (hZm.comp (measurable_id.prodMk measurable_const))
      (fun t ht hZ j hj => hi i j (Ne.symm hj) t ht hZ) hz
  let Q := {w | N w (S w) = 1}
  have hQ : MeasurableSet Q := measurableSet_eq_fun hNm measurable_const
  have hEvent : ({w | ComponentClaimPrePost n C i x A w} : Set Ω) =ᵐ[P] Q := by
    filter_upwards [hNae] with w hw
    apply propext
    change ComponentClaimPrePost n C i x A w ↔ N w (S w) = 1
    by_cases ht : ComponentClaimPrePost n C i x A w
    · simp [hw,ht]
    · rw [hw,if_neg ht]
      exact iff_of_false ht zero_ne_one
  calc
    P {w | ComponentClaimPrePost n C i x A w} = P Q := measure_congr hEvent
    _ = ∫⁻ w, Q.indicator (1 : Ω → ℝ≥0∞) w ∂P := (lintegral_indicator_one hQ).symm
    _ = ∫⁻ w, N w (S w) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hNae] with w hw
      by_cases ht : ComponentClaimPrePost n C i x A w
      · have hmem : w ∈ Q := hw.trans (if_pos ht)
        rw [indicator_of_mem hmem,hw,if_pos ht]
        rfl
      · have hmem : w ∉ Q := (hw.trans (if_neg ht)).trans_ne zero_ne_one
        rw [indicator_of_notMem hmem,hw,if_neg ht]
    _ = ∫⁻ t, ∫⁻ w, (B i).ν {z : ℝ | ((t,w),z) ∈ E} ∂P ∂positiveTimeLebesgue :=
      actualMarkedClockPredictableSetCompensationV1 (B i) E hE
    _ = ∫⁻ y, (B i).ν {z : ℝ | (y,y+z) ∈ A ∧ y+z<0} ∂U := by
      rw [hOcc _ k]
      apply lintegral_congr
      intro t
      apply lintegral_congr
      intro w
      by_cases ht : (t : WithTop ℝ≥0) ≤ τ w
      · rw [if_pos ht]
        congr 1
        ext z
        exact ⟨fun hz => ⟨hz.2.2,hz.2.1⟩,fun hz => ⟨ht,hz.2,hz.1⟩⟩
      · rw [if_neg ht]
        have he : {z : ℝ | ((t,w),z) ∈ E} = ∅ := by
          ext z
          exact iff_false_intro (fun hz => ht hz.1)
        rw [he,measure_empty]
    _ = _ := hkernel
