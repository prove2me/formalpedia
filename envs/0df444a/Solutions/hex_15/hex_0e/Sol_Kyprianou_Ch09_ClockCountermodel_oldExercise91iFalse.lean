-- Prove2me | solution 1 for Kyprianou.Ch09.ClockCountermodel.oldExercise91iFalse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:42:24.289481+00:00
-- url     : https://prove2.me/submissions/b6e85c3d-393a-49d1-98f3-28ad455779ae

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Definitions.hex_3d.hex_57.Def_Kyprianou_Ch09_ClockCountermodel

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators

open Kyprianou.Ch09 Kyprianou.Ch09.ClockCountermodel


private def X (t : ℝ≥0) (_ : Unit) : ℝ := t

private theorem drift_levy :
    letI : MeasurableSpace Unit := ⊥
    LevyFoundations.IsLevyProcess X (Measure.dirac ()) := by
  letI : MeasurableSpace Unit := ⊥
  let P : Measure Unit := Measure.dirac ()
  refine ⟨by funext w; simp [X], ?_, ?_, ?_⟩
  · intro n t ht
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S sets hs
    let c := fun i : Fin n => (t i.succ : ℝ) - (t i.castSucc : ℝ)
    change P (⋂ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i) =
      ∏ i ∈ S, P ((fun _ : Unit => c i) ⁻¹' sets i)
    by_cases hall : ∀ i ∈ S, c i ∈ sets i
    · have hpre : ∀ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i = univ := by
        intro i hi
        ext w
        simp [hall i hi]
      have hI : (⋂ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i) = univ := by
        ext w
        simpa using hall
      rw [hI]
      simp only [measure_univ]
      exact (Finset.prod_eq_one fun i hi => by rw [hpre i hi, measure_univ]).symm
    · push_neg at hall
      obtain ⟨i, hi, hni⟩ := hall
      have hpre : (fun _ : Unit => c i) ⁻¹' sets i = ∅ := by
        ext w
        simp [hni]
      have hI : (⋂ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun w hw =>
          hni ((mem_iInter.mp (mem_iInter.mp hw i)) hi)
      rw [hI, measure_empty]
      exact (Finset.prod_eq_zero hi (by rw [hpre, measure_empty])).symm
  · intro s h
    change IdentDistrib (fun _ : Unit => ((s + h : ℝ≥0) : ℝ) - s)
      (fun _ : Unit => (h : ℝ) - ((0 : ℝ≥0) : ℝ)) P P
    simp only [NNReal.coe_add, add_sub_cancel_left, NNReal.coe_zero, sub_zero]
    exact IdentDistrib.refl measurable_const.aemeasurable
  · refine ae_of_all _ fun w t => ?_
    exact ⟨NNReal.continuous_coe.continuousWithinAt, (t : ℝ),
      NNReal.continuous_coe.continuousWithinAt⟩

private theorem drift_source :
    letI : MeasurableSpace Unit := ⊥
    B1.SourceModel (Measure.dirac ()) X
      (⊥ : Filtration ℝ≥0 (⊥ : MeasurableSpace Unit)) := by
  letI : MeasurableSpace Unit := ⊥
  refine ⟨drift_levy, ?_, ?_⟩
  · intro t
    change (⊥ : MeasurableSpace Unit) = PerfCorrMSQ.natFiltr X t ⊔ _
    apply le_antisymm bot_le
    apply sup_le
    · apply iSup₂_le
      intro i hi
      exact measurable_const.comap_le
    · apply MeasurableSpace.generateFrom_le
      intro A hA
      by_cases h : () ∈ A
      · have hAu : A = univ := by ext w; cases w; simp [h]
        simpa [hAu] using (@MeasurableSet.univ Unit (⊥ : MeasurableSpace Unit))
      · have hAe : A = ∅ := by ext w; cases w; simp [h]
        simpa [hAe] using (@MeasurableSet.empty Unit (⊥ : MeasurableSpace Unit))
  · intro t
    change (⊥ : MeasurableSpace Unit) = ⨅ s ∈ Ioi t, ⊥
    apply le_antisymm bot_le
    exact iInf₂_le (f := fun (s : ℝ≥0) (_ : s ∈ Ioi t) => (⊥ : MeasurableSpace Unit))
      (t + 1) (by simp)

private theorem horizon : B1.ExponentialHorizon ν 1 clock :=
  Or.inr ⟨zero_lt_one, fun t => by simpa only [neg_one_mul] using clock_tail t⟩

private theorem finite_sup (s : ℝ≥0) (w : Unit) :
    B1.pathSupAt X (↑s) w = (s : ℝ) := by
  unfold B1.pathSupAt
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨(s : ℝ), s, (show (s : WithTop ℝ≥0) ≤ ↑s from le_rfl), rfl⟩
  · rintro b ⟨z, hz, rfl⟩
    exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hz)
  · intro y hy
    exact ⟨(s : ℝ), ⟨s, (show (s : WithTop ℝ≥0) ≤ ↑s from le_rfl), rfl⟩, hy⟩

private theorem observed_sup (w : Unit) (η : Space) : B1.pathSupAt X (clock η) w = observed η := by
  unfold clock observed
  split
  · exact finite_sup _ _
  · exact finite_sup _ _

private theorem malformed_clock_moment_zero :
    letI : MeasurableSpace Unit := ⊥
    (∫ p : Unit × Space,
      Real.exp (-B1.pathSupAt X (clock p.2) p.1) ∂((Measure.dirac ()).prod ν)) = 0 := by
  letI : MeasurableSpace Unit := ⊥
  simp only [observed_sup]
  exact exp_observed_integral_dirac_unit ⊥

private theorem crossing_immediate (w : Unit) :
    B1.firstWeakAbove (fun t ξ => 1 + X t ξ) 1 w = (0 : WithTop ℝ≥0) := by
  apply le_antisymm ?_ zero_le
  apply sInf_le
  exact ⟨0, by simp [X], rfl⟩

theorem solution : ¬ Kyprianou.Ch09.exercise9_1_i := by
  intro he
  letI : MeasurableSpace Unit := ⊥
  let P : Measure Unit := Measure.dirac ()
  let F : Filtration ℝ≥0 (⊥ : MeasurableSpace Unit) := ⊥
  have hd : B1.Exercise91Domain P ν X 1 clock := ⟨horizon, Or.inl zero_lt_one⟩
  have hh := he P ν F X clock 1 drift_source hd 1 1 zero_lt_one
  have hobs (p : Unit × Space) : 1 ≤ 1 + B1.pathSupAt X (clock p.2) p.1 := by
    rw [observed_sup]
    exact le_add_of_nonneg_right (by unfold observed; split <;> positivity)
  dsimp only [P] at hh
  simp only [malformed_clock_moment_zero, div_zero, sub_zero, hobs, if_true, crossing_immediate] at hh
  simp [X] at hh
