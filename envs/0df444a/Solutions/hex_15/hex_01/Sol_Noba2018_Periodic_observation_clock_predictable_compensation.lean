-- Prove2me | solution 1 for Noba2018.Periodic.observation_clock_predictable_compensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:32:22.657717+00:00
-- url     : https://prove2.me/submissions/d3a707b9-3f00-4ed6-b1c0-0866ca8f86e3

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_b7.hex_67.Thm_Noba2018_Periodic_observation_increment_weighted_mean
import Theorems.hex_43.hex_31.Thm_Noba2018_Periodic_sum_observation_measure_eq_count_increment
import Theorems.hex_88.hex_ad.Thm_Noba2018_Periodic_predictable_measure_eq_of_initial_and_tails
import Theorems.hex_1f.hex_b0.Thm_Noba2018_Periodic_finite_time_window_measure_facts

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

private theorem predictableObservationMeasureEqOfRectanglesLocal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (H : ℝ≥0) (M : Measure ℝ≥0) [SFinite M]
    (hM0 : M {0} = 0) (hM : ∀ s : ℝ≥0, M (Ioi s) = (H-s : ℝ≥0))
    (hMtotal : M univ = (H : ℝ≥0∞))
    (hClock : ∀ s ≤ H, ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      (∑' n, P {ω | T n ω ∈ Ioc s H ∧ ω ∈ A}) =
        ((Real.toNNReal r : ℝ≥0∞) * (H-s : ℝ≥0)) * P A)
    (hExt : ∀ μ ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable,
      μ univ ≠ ⊤ → μ univ = ν univ →
      (∀ A : Set Ω, MeasurableSet[𝓕 0] A → μ ({0} ×ˢ A) = ν ({0} ×ˢ A)) →
      (∀ s : ℝ≥0, ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
        μ (Ioi s ×ˢ A) = ν (Ioi s ×ˢ A)) → μ = ν) :
    let m := (inferInstance : MeasurableSpace (ℝ≥0 × Ω))
    let obs : Measure (ℝ≥0 × Ω) :=
      Measure.sum fun n => (P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω,ω))
    let vol : Measure (ℝ≥0 × Ω) := (Real.toNNReal r : ℝ≥0∞) • M.prod P
    @Measure.map _ _ m 𝓕.predictable id obs = @Measure.map _ _ m 𝓕.predictable id vol := by
  letI : IsProbabilityMeasure P := L.isProbability
  intro m obs vol
  have hp : 𝓕.predictable ≤ m :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (𝓕.le _ _ hA))
      (fun s A hA => measurableSet_Ioi.prod (𝓕.le _ _ hA))
  have hid : @Measurable _ _ m 𝓕.predictable id := Measurable.mono measurable_id le_rfl hp
  let μ := @Measure.map _ _ m 𝓕.predictable id obs
  let ν := @Measure.map _ _ m 𝓕.predictable id vol
  have hmap (U : Set (ℝ≥0 × Ω)) (hU : MeasurableSet[𝓕.predictable] U) :
      μ U = obs U ∧ ν U = vol U := by
    exact ⟨Measure.map_apply hid hU, Measure.map_apply hid hU⟩
  have hab (U : Set (ℝ≥0 × Ω)) (hU : MeasurableSet[m] U) :
      obs U = ∑' n, P {ω | (T n ω,ω) ∈ U ∧ T n ω ≤ H} := by
    change (Measure.sum fun n => (P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω,ω))) U = _
    rw [Measure.sum_apply _ hU]
    congr 1
    funext n
    have hh := (hT.2.1 n).prodMk measurable_id
    exact (Measure.map_apply hh hU).trans (Measure.restrict_apply (hh hU))
  have hInit (A : Set Ω) (hA : MeasurableSet[𝓕 0] A) :
      μ ({0} ×ˢ A) = ν ({0} ×ˢ A) := by
    have hU : MeasurableSet[𝓕.predictable] (({0} : Set ℝ≥0) ×ˢ A) :=
      measurableSet_predictable_singleton_bot_prod hA
    have h0 (n : ℕ) (ω : Ω) : 0 < T n ω := (hT.2.2.1 ω).1.trans_le
      ((hT.2.2.1 ω).2.1.monotone (Nat.zero_le n))
    rw [(hmap _ hU).1,(hmap _ hU).2,hab _ (hp _ hU)]
    change _ = (Real.toNNReal r : ℝ≥0∞) • (M.prod P) ({0} ×ˢ A)
    have hNull (i : ℕ) : P {ω | (T i ω = 0 ∧ ω ∈ A) ∧ T i ω ≤ H} = 0 := by
      have he : {ω | (T i ω = 0 ∧ ω ∈ A) ∧ T i ω ≤ H} = ∅ :=
        eq_empty_iff_forall_notMem.2 (fun ω h => (h0 i ω).ne' h.1.1)
      simp [he]
    simp [Measure.prod_prod,hM0,hNull]
  have hTail (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
      μ (Ioi s ×ˢ A) = ν (Ioi s ×ˢ A) := by
    have hU := measurableSet_predictable_Ioi_prod hA
    rw [(hmap _ hU).1,(hmap _ hU).2,hab _ (hp _ hU)]
    change _ = (Real.toNNReal r : ℝ≥0∞) • (M.prod P) (Ioi s ×ˢ A)
    have he (n : ℕ) : {ω | (T n ω,ω) ∈ Ioi s ×ˢ A ∧ T n ω ≤ H} =
        {ω | T n ω ∈ Ioc s H ∧ ω ∈ A} := by
      ext ω
      simp only [mem_setOf_eq, mem_prod, mem_Ioi, mem_Ioc]
      tauto
    simp_rw [he,Measure.prod_prod,hM,smul_eq_mul,← mul_assoc]
    by_cases h : s ≤ H
    · exact hClock s h A hA
    · have hEmpty : Ioc s H = ∅ := Ioc_eq_empty (not_lt_of_ge (le_of_not_ge h))
      simp [hEmpty,tsub_eq_zero_of_le (le_of_not_ge h)]
  have heq : μ univ = ν univ := by
    have h0 := hInit univ MeasurableSet.univ
    have h1 := hTail 0 univ MeasurableSet.univ
    have he : ({0} : Set ℝ≥0) ×ˢ (univ : Set Ω) ∪ Ioi 0 ×ˢ univ = univ := by
      ext z
      simp only [mem_union,mem_prod,mem_singleton_iff,mem_univ,and_true,mem_Ioi,iff_true]
      rcases eq_or_lt_of_le (show 0 ≤ z.1 from zero_le) with he | he
      · exact Or.inl he.symm
      · exact Or.inr he
    have hd : Disjoint (({0} : Set ℝ≥0) ×ˢ (univ : Set Ω)) (Ioi 0 ×ˢ univ) := by
      refine disjoint_left.2 fun z hz₁ hz₂ => ?_
      have he : z.1 = 0 := hz₁.1
      have hh : 0 < z.1 := hz₂.1
      simpa [he] using hh
    have hm : MeasurableSet[𝓕.predictable] (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)) :=
      measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) MeasurableSet.univ
    rw [← he, measure_union (μ := μ) hd hm,
      measure_union (μ := ν) hd hm, h0, h1]
  apply hExt μ ν ?_ heq hInit hTail
  rw [heq,(hmap univ MeasurableSet.univ).2]
  change (Real.toNNReal r : ℝ≥0∞) * (M.prod P) univ ≠ ⊤
  rw [← Set.univ_prod_univ, Measure.prod_prod, hMtotal, measure_univ, mul_one]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top

private theorem observationCompensationOfPredictableMeasureEqualityLocal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (H : ℝ≥0) (M : Measure ℝ≥0)
    (hEq : let m := (inferInstance : MeasurableSpace (ℝ≥0 × Ω))
      let obs : Measure (ℝ≥0 × Ω) :=
        Measure.sum fun n => (P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω,ω))
      let vol : Measure (ℝ≥0 × Ω) := (Real.toNNReal r : ℝ≥0∞) • M.prod P
      @Measure.map _ _ m 𝓕.predictable id obs = @Measure.map _ _ m 𝓕.predictable id vol)
    (g : ℝ≥0 × Ω → ℝ≥0∞) (hg : Measurable[𝓕.predictable] g) :
    (∫⁻ ω, ∑' n, if T n ω ≤ H then g (T n ω,ω) else 0 ∂P) =
      (Real.toNNReal r : ℝ≥0∞) * ∫⁻ z, g z ∂(M.prod P) := by
  let m := (inferInstance : MeasurableSpace (ℝ≥0 × Ω))
  let obs : Measure (ℝ≥0 × Ω) :=
    Measure.sum fun n => (P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω,ω))
  let vol : Measure (ℝ≥0 × Ω) := (Real.toNNReal r : ℝ≥0∞) • M.prod P
  have hp : 𝓕.predictable ≤ m :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (𝓕.le _ _ hA))
      (fun s A hA => measurableSet_Ioi.prod (𝓕.le _ _ hA))
  have hid : @Measurable _ _ m 𝓕.predictable id := Measurable.mono measurable_id le_rfl hp
  have hg' : Measurable g := hg.mono hp le_rfl
  change @Measure.map _ _ m 𝓕.predictable id obs = @Measure.map _ _ m 𝓕.predictable id vol at hEq
  have hL : (∫⁻ z, g z ∂obs) = ∫⁻ z, g z ∂vol := by
    have E₁ := @lintegral_map (ℝ≥0 × Ω) (ℝ≥0 × Ω) m 𝓕.predictable obs g id hg hid
    have E₂ := @lintegral_map (ℝ≥0 × Ω) (ℝ≥0 × Ω) m 𝓕.predictable vol g id hg hid
    exact E₁.symm.trans ((congrArg (fun μ : @Measure (ℝ≥0 × Ω) 𝓕.predictable =>
      @lintegral (ℝ≥0 × Ω) 𝓕.predictable μ g) hEq).trans E₂)
  have hm (n : ℕ) : Measurable (fun ω ↦ (T n ω,ω)) := (hT.2.1 n).prodMk measurable_id
  have hWin (n : ℕ) : MeasurableSet {ω | T n ω ≤ H} :=
    measurableSet_le (hT.2.1 n) measurable_const
  have hTerm (n : ℕ) :
      Measurable (fun ω => if T n ω ≤ H then g (T n ω,ω) else 0) :=
    Measurable.ite (hWin n) (hg'.comp (hm n)) measurable_const
  calc
    (∫⁻ ω, ∑' n, if T n ω ≤ H then g (T n ω,ω) else 0 ∂P)
        = ∑' n, ∫⁻ ω, (if T n ω ≤ H then g (T n ω,ω) else 0) ∂P :=
      lintegral_tsum fun n => (hTerm n).aemeasurable
    _ = ∑' n, ∫⁻ z, g z ∂((P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω,ω))) := by
      congr 1
      funext n
      rw [lintegral_map hg' (hm n)]
      exact lintegral_indicator (hWin n) (fun ω => g (T n ω,ω))
    _ = ∫⁻ z, g z ∂obs := (lintegral_sum_measure (f := g) _).symm
    _ = _ := by rw [hL]; exact lintegral_smul_measure (Real.toNNReal r : ℝ≥0∞) g

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (H : ℝ≥0) (g : ℝ≥0 × Ω → ℝ≥0∞) (hg : Measurable[𝓕.predictable] g) :
    (∫⁻ ω, ∑' n, if T n ω ≤ H then g (T n ω,ω) else 0 ∂P) =
      ENNReal.ofReal r * ∫⁻ t in Icc (0 : ℝ) (H : ℝ), ∫⁻ ω, g (Real.toNNReal t,ω) ∂P ∂volume := by
  letI : IsProbabilityMeasure P := L.isProbability
  let M := ((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))).map Real.toNNReal
  obtain ⟨hM0,hMtail,hMtotal⟩ := finite_time_window_measure_facts H
  letI : IsFiniteMeasure M := ⟨by change _ < ⊤; rw [hMtotal]; exact ENNReal.coe_lt_top⟩
  have hCount (ω : Ω) := (count_path_geometry T ω (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2).1
  have hRect (s : ℝ≥0) (hs : s ≤ H) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
      (∑' n, P {ω | T n ω ∈ Ioc s H ∧ ω ∈ A}) =
        ((Real.toNNReal r : ℝ≥0∞) * (H-s : ℝ≥0)) * P A := by
    rw [sum_observation_measure_eq_count_increment L r T hT hCount s H A (𝓕.le _ _ hA)]
    have hw : Measurable[𝓕 s] (A.indicator (fun _ : Ω => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hA
    have hInt : (∫⁻ ω, A.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω ∂P) = P A :=
      lintegral_indicator_one (𝓕.le _ _ hA)
    rw [observation_increment_weighted_mean L r T hT s H hs _ hw, hInt, ENNReal.coe_mul]
  have hEq := predictableObservationMeasureEqOfRectanglesLocal L r T hT H M
    hM0 hMtail hMtotal hRect (predictable_measure_eq_of_initial_and_tails 𝓕)
  have hc := observationCompensationOfPredictableMeasureEqualityLocal L r T hT H M hEq g hg
  rw [hc]
  have hp : 𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (𝓕.le _ _ hA))
      (fun s A hA => measurableSet_Ioi.prod (𝓕.le _ _ hA))
  have hg' : Measurable g := hg.mono hp le_rfl
  rw [lintegral_prod g hg'.aemeasurable]
  change ENNReal.ofReal r * (∫⁻ t, ∫⁻ ω, g (t,ω) ∂P ∂M) = _
  unfold M
  rw [lintegral_map hg'.lintegral_prod_right' measurable_real_toNNReal]
