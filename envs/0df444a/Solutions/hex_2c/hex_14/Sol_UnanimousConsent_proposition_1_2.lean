-- Prove2me | solution 2 for UnanimousConsent.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:16:38.58979+00:00
-- url     : https://prove2.me/submissions/69ffb267-d961-487d-b5fc-865a4bd105ce

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes

open MeasureTheory Set Filter
open scoped Topology
open UnanimousConsent

noncomputable section

private lemma measurableSet_stateSpace : MeasurableSet stateSpace := measurableSet_Icc

private lemma null_singleton (E : Env) (hE : E.Standing) (c : ℝ) : E.G {c} = 0 :=
  hE.G_density Real.volume_singleton

private lemma measurableSet_thresholdSet (t : ℝ) : MeasurableSet (thresholdSet t) :=
  measurableSet_stateSpace.inter measurableSet_Ici

private lemma thresholdSet_sub (t : ℝ) : thresholdSet t ⊆ stateSpace :=
  inter_subset_left

private lemma ae_mem_stateSpace (E : Env) (hE : E.Standing) :
    ∀ᵐ θ ∂E.G, θ ∈ stateSpace := by
  rw [Filter.Eventually, mem_ae_iff]
  exact hE.G_supp

private lemma integrable_id_G (E : Env) (hE : E.Standing) :
    Integrable (fun θ : ℝ => θ) E.G := by
  haveI := hE.G_prob
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_stateSpace E hE] with θ hθ
  rw [Real.norm_eq_abs, abs_le]
  exact hθ

private lemma setIntegral_stateSpace_id (E : Env) (hE : E.Standing) :
    ∫ θ in stateSpace, θ ∂E.G = priorMean E.G := by
  have h_compl : ∫ θ in stateSpaceᶜ, θ ∂E.G = 0 := by
    rw [Measure.restrict_eq_zero.mpr hE.G_supp, integral_zero_measure]
  have h := integral_add_compl measurableSet_stateSpace (integrable_id_G E hE)
  rw [h_compl, add_zero] at h
  exact h

private lemma setIntegral_inter_diff (E : Env) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {f : ℝ → ℝ} (hf : Integrable f E.G) :
    ∫ θ in A, f θ ∂E.G = ∫ θ in A ∩ B, f θ ∂E.G + ∫ θ in A \ B, f θ ∂E.G := by
  have h_disj : Disjoint (A ∩ B) (A \ B) := disjoint_sdiff_self_right.mono_left inter_subset_right
  rw [← setIntegral_union h_disj (hA.diff hB) hf.integrableOn hf.integrableOn, inter_union_diff]

private lemma measureReal_inter_diff (E : Env) [IsFiniteMeasure E.G] {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    E.G.real A = E.G.real (A ∩ B) + E.G.real (A \ B) := by
  have h_disj : Disjoint (A ∩ B) (A \ B) := disjoint_sdiff_self_right.mono_left inter_subset_right
  rw [← measureReal_union h_disj (hA.diff hB), inter_union_diff]

private lemma measure_restrict_ne_zero (E : Env) {S : Set ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hae : ∀ᵐ θ ∂(E.G.restrict S), f θ = 0) :
    E.G (S ∩ {θ : ℝ | f θ ≠ 0}) = 0 := by
  have h_ae : E.G.restrict S {θ : ℝ | f θ ≠ 0} = 0 := ae_iff.mp hae
  have h_meas : MeasurableSet {θ : ℝ | f θ ≠ 0} := hf (measurableSet_singleton 0).compl
  rw [Measure.restrict_apply h_meas, inter_comm] at h_ae
  exact h_ae

private lemma setIntegral_u_eq_id (E : Env) (hu : E.UIsState) {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ stateSpace) :
    ∫ θ in S, E.u θ ∂E.G = ∫ θ in S, θ ∂E.G :=
  setIntegral_congr_fun hS_meas fun θ hθ => hu θ (hS_sub hθ)

private lemma setIntegral_v_eq (E : Env) (hE : E.Standing) (h5 : E.IsSec5)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ stateSpace)
    {l : ℝ} (hl : l ∈ E.Λ) :
    ∫ θ in S, E.v θ l ∂E.G = l * E.G.real S - ∫ θ in S, θ ∂E.G := by
  haveI := hE.G_prob
  have h_congr : ∫ θ in S, E.v θ l ∂E.G = ∫ θ in S, (l - θ) ∂E.G :=
    setIntegral_congr_fun hS_meas fun θ hθ => h5.2.1 θ (hS_sub hθ) l hl
  rw [h_congr, integral_sub (integrable_const l).integrableOn (integrable_id_G E hE).integrableOn,
    setIntegral_const, smul_eq_mul, mul_comm]

private lemma priorMean_split (E : Env) (hE : E.Standing)
    {Θ₁ : Set ℝ} (hΘ₁_meas : MeasurableSet Θ₁) (hΘ₁_sub : Θ₁ ⊆ stateSpace) :
    priorMean E.G = ∫ θ in Θ₁, θ ∂E.G + ∫ θ in stateSpace \ Θ₁, θ ∂E.G := by
  rw [← setIntegral_stateSpace_id E hE,
    setIntegral_inter_diff E measurableSet_stateSpace hΘ₁_meas (integrable_id_G E hE),
    inter_eq_self_of_subset_right hΘ₁_sub]

private def accSet (E : Env) (Θ₁ : Set ℝ) : Set ℝ :=
  {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G}

private lemma measurableSet_accSet (E : Env) (hE : E.Standing) (h5 : E.IsSec5)
    {Θ₁ : Set ℝ} (hΘ₁_meas : MeasurableSet Θ₁) (hΘ₁_sub : Θ₁ ⊆ stateSpace) :
    MeasurableSet (accSet E Θ₁) := by
  have h_eq : accSet E Θ₁ = E.Λ ∩ {l : ℝ | 0 ≤ l * E.G.real Θ₁ - ∫ θ in Θ₁, θ ∂E.G} := by
    ext l
    simp only [accSet, mem_setOf_eq, mem_inter_iff]
    exact ⟨fun ⟨hl, hv⟩ => ⟨hl, by rwa [setIntegral_v_eq E hE h5 hΘ₁_meas hΘ₁_sub hl] at hv⟩,
      fun ⟨hl, hv⟩ => ⟨hl, by rwa [setIntegral_v_eq E hE h5 hΘ₁_meas hΘ₁_sub hl]⟩⟩
  rw [h_eq]
  refine hE.Λ_meas.inter ?_
  have h_closed : IsClosed {l : ℝ | 0 ≤ l * E.G.real Θ₁ - ∫ θ in Θ₁, θ ∂E.G} :=
    isClosed_le continuous_const ((continuous_id.mul continuous_const).sub continuous_const)
  exact h_closed.measurableSet

private lemma thresholdSet_feasible_of_nonpos (E : Env) (hE : E.Standing) (h5 : E.IsSec5)
    {t : ℝ} (ht : t ≤ 0) : E.PStarFeasible (thresholdSet t) := by
  refine ⟨measurableSet_thresholdSet t, thresholdSet_sub t, fun _ => ?_⟩
  rw [setIntegral_u_eq_id E h5.1 (measurableSet_stateSpace.diff (measurableSet_thresholdSet t)) diff_subset]
  refine setIntegral_nonpos (measurableSet_stateSpace.diff (measurableSet_thresholdSet t)) fun θ hθ => ?_
  have h_lt : θ < t := by
    by_contra h_ge
    push_neg at h_ge
    exact hθ.2 ⟨hθ.1, h_ge⟩
  exact h_lt.le.trans ht

private lemma ae_ne_point (E : Env) (hE : E.Standing) (t₀ : ℝ) :
    ∀ᵐ θ ∂E.G, θ ≠ t₀ := by
  rw [Filter.Eventually, mem_ae_iff]
  have h_set : ({θ : ℝ | θ ≠ t₀}ᶜ : Set ℝ) = {t₀} := by ext θ; simp
  rw [h_set]
  exact null_singleton E hE t₀

private lemma thresholdSet_mass_continuous (E : Env) (hE : E.Standing) :
    Continuous (fun t : ℝ => E.G.real (thresholdSet t)) := by
  haveI := hE.G_prob
  refine continuous_iff_seqContinuous.mpr fun u t₀ hu => ?_
  have h_eq : ∀ t : ℝ, E.G.real (thresholdSet t) =
      ∫ θ, (thresholdSet t).indicator (fun _ => (1 : ℝ)) θ ∂E.G := fun t => by
    rw [integral_indicator (measurableSet_thresholdSet t), setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [h_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (measurable_const.indicator (measurableSet_thresholdSet (u n))).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Filter.Eventually.of_forall fun θ => by
      by_cases h : θ ∈ thresholdSet (u n) <;> simp [h, Real.norm_eq_abs])
    ?_
  filter_upwards [ae_ne_point E hE t₀] with θ hθ
  rcases lt_or_gt_of_ne hθ with hlt | hgt
  · have h_not : θ ∉ thresholdSet t₀ := fun h => not_le_of_gt hlt h.2
    have h_ev : ∀ᶠ n in Filter.atTop, θ < u n := (tendsto_order.1 hu).1 θ hlt
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h_ev] with n hn
    have h_not_n : θ ∉ thresholdSet (u n) := fun h => not_le_of_gt hn h.2
    simp [h_not, h_not_n]
  · have h_ev : ∀ᶠ n in Filter.atTop, u n < θ := (tendsto_order.1 hu).2 θ hgt
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h_ev] with n hn
    by_cases hss : θ ∈ stateSpace
    · have h1 : θ ∈ thresholdSet (u n) := ⟨hss, hn.le⟩
      have h2 : θ ∈ thresholdSet t₀ := ⟨hss, hgt.le⟩
      simp [h1, h2]
    · have h1 : θ ∉ thresholdSet (u n) := fun h => hss h.1
      have h2 : θ ∉ thresholdSet t₀ := fun h => hss h.1
      simp [h1, h2]

private lemma thresholdSet_mean_continuous (E : Env) (hE : E.Standing) :
    Continuous (fun t : ℝ => ∫ θ in thresholdSet t, θ ∂E.G) := by
  haveI := hE.G_prob
  refine continuous_iff_seqContinuous.mpr fun u t₀ hu => ?_
  have h_eq : ∀ t : ℝ, ∫ θ in thresholdSet t, θ ∂E.G =
      ∫ θ, (thresholdSet t).indicator (fun θ => θ) θ ∂E.G := fun t => by
    rw [integral_indicator (measurableSet_thresholdSet t)]
  simp_rw [h_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (measurable_id.indicator (measurableSet_thresholdSet (u n))).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ?_) ?_
  · filter_upwards with θ
    by_cases h : θ ∈ thresholdSet (u n)
    · rw [indicator_of_mem h, Real.norm_eq_abs, abs_le]; exact h.1
    · rw [indicator_of_notMem h, norm_zero]; norm_num
  · filter_upwards [ae_ne_point E hE t₀] with θ hθ
    rcases lt_or_gt_of_ne hθ with hlt | hgt
    · have h_not : θ ∉ thresholdSet t₀ := fun h => not_le_of_gt hlt h.2
      have h_ev : ∀ᶠ n in Filter.atTop, θ < u n := (tendsto_order.1 hu).1 θ hlt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_ev] with n hn
      have h_not_n : θ ∉ thresholdSet (u n) := fun h => not_le_of_gt hn h.2
      simp [h_not, h_not_n]
    · have h_ev : ∀ᶠ n in Filter.atTop, u n < θ := (tendsto_order.1 hu).2 θ hgt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_ev] with n hn
      by_cases hss : θ ∈ stateSpace
      · have h1 : θ ∈ thresholdSet (u n) := ⟨hss, hn.le⟩
        have h2 : θ ∈ thresholdSet t₀ := ⟨hss, hgt.le⟩
        simp [h1, h2]
      · have h1 : θ ∉ thresholdSet (u n) := fun h => hss h.1
        have h2 : θ ∉ thresholdSet t₀ := fun h => hss h.1
        simp [h1, h2]

private lemma thresholdSet_symmDiff_null_of_zero_int (E : Env) (hE : E.Standing)
    {Θ₁ : Set ℝ} (hΘ₁_meas : MeasurableSet Θ₁) (hΘ₁_sub : Θ₁ ⊆ stateSpace)
    {t : ℝ}
    (hD0 : ∫ θ in thresholdSet t \ Θ₁, (θ - t) ∂E.G +
        ∫ θ in Θ₁ \ thresholdSet t, (t - θ) ∂E.G = 0) :
    E.G (symmDiff Θ₁ (thresholdSet t)) = 0 := by
  haveI := hE.G_prob
  have h_int_id := integrable_id_G E hE
  have h_int1 : IntegrableOn (fun θ => θ - t) (thresholdSet t \ Θ₁) E.G :=
    (h_int_id.sub (integrable_const t)).integrableOn
  have h_int2 : IntegrableOn (fun θ => t - θ) (Θ₁ \ thresholdSet t) E.G :=
    ((integrable_const t).sub h_int_id).integrableOn
  have h_nn1 : 0 ≤ ∫ θ in thresholdSet t \ Θ₁, (θ - t) ∂E.G :=
    setIntegral_nonneg ((measurableSet_thresholdSet t).diff hΘ₁_meas) fun θ hθ => sub_nonneg.mpr hθ.1.2
  have h_nn2 : 0 ≤ ∫ θ in Θ₁ \ thresholdSet t, (t - θ) ∂E.G :=
    setIntegral_nonneg (hΘ₁_meas.diff (measurableSet_thresholdSet t)) fun θ hθ => by
      have h_lt : θ < t := by
        by_contra h_ge; push_neg at h_ge
        exact hθ.2 ⟨hΘ₁_sub hθ.1, h_ge⟩
      linarith
  have h1_zero : ∫ θ in thresholdSet t \ Θ₁, (θ - t) ∂E.G = 0 := by linarith
  have h2_zero : ∫ θ in Θ₁ \ thresholdSet t, (t - θ) ∂E.G = 0 := by linarith
  have hae1 : ∀ᵐ θ ∂(E.G.restrict (thresholdSet t \ Θ₁)), θ - t = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ h_int1).mp h1_zero
    filter_upwards [ae_restrict_mem ((measurableSet_thresholdSet t).diff hΘ₁_meas)] with θ hθ
    exact sub_nonneg.mpr hθ.1.2
  have hae2 : ∀ᵐ θ ∂(E.G.restrict (Θ₁ \ thresholdSet t)), t - θ = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ h_int2).mp h2_zero
    filter_upwards [ae_restrict_mem (hΘ₁_meas.diff (measurableSet_thresholdSet t))] with θ hθ
    have h_lt : θ < t := by
      by_contra h_ge; push_neg at h_ge
      exact hθ.2 ⟨hΘ₁_sub hθ.1, h_ge⟩
    exact sub_nonneg.mpr h_lt.le
  have h_null1 : E.G (thresholdSet t \ Θ₁) = 0 := by
    have h_inter := measure_restrict_ne_zero E (measurable_id.sub measurable_const) hae1
    have h_union : thresholdSet t \ Θ₁ ⊆ ((thresholdSet t \ Θ₁) ∩ {θ | θ - t ≠ 0}) ∪ {t} := by
      intro θ hθ; by_cases h : θ = t
      · exact Or.inr h
      · exact Or.inl ⟨hθ, sub_ne_zero.mpr h⟩
    exact measure_mono_null h_union (measure_union_null h_inter (null_singleton E hE t))
  have h_null2 : E.G (Θ₁ \ thresholdSet t) = 0 := by
    have h_inter := measure_restrict_ne_zero E (measurable_const.sub measurable_id) hae2
    have h_s : Θ₁ \ thresholdSet t ⊆ (Θ₁ \ thresholdSet t) ∩ {θ | t - θ ≠ 0} := by
      intro θ hθ
      have h_lt : θ < t := by
        by_contra h_ge; push_neg at h_ge
        exact hθ.2 ⟨hΘ₁_sub hθ.1, h_ge⟩
      exact ⟨hθ, sub_ne_zero.mpr (ne_of_gt h_lt)⟩
    exact measure_mono_null h_s h_inter
  rw [symmDiff_def]
  exact measure_union_null h_null2 h_null1

private lemma measureReal_eq_of_symmDiff_null (E : Env) [IsFiniteMeasure E.G]
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsd : E.G (symmDiff A B) = 0) : E.G.real A = E.G.real B := by
  have h1 : E.G (A \ B) = 0 := measure_mono_null subset_union_left hsd
  have h2 : E.G (B \ A) = 0 := measure_mono_null subset_union_right hsd
  have hg1 : E.G.real A = E.G.real (A ∩ B) := by
    rw [measureReal_inter_diff E hA hB]
    simp [measureReal_def, h1]
  have hg2 : E.G.real B = E.G.real (B ∩ A) := by
    rw [measureReal_inter_diff E hB hA]
    simp [measureReal_def, h2]
  rw [hg1, hg2, inter_comm]

private lemma threshold_comparison (E : Env) (hE : E.Standing) (h5 : E.IsSec5)
    {Θ₁ : Set ℝ} (hΘ₁_feas : E.PStarFeasible Θ₁) (hJ_pos : 0 < E.J Θ₁) :
    ∃ t ∈ Icc (-1 : ℝ) 0,
      ∫ θ in thresholdSet t, θ ∂E.G = ∫ θ in Θ₁, θ ∂E.G ∧
      E.G.real Θ₁ ≤ E.G.real (thresholdSet t) ∧
      E.J Θ₁ ≤ E.J (thresholdSet t) ∧
      (E.G.real Θ₁ = E.G.real (thresholdSet t) → E.G (symmDiff Θ₁ (thresholdSet t)) = 0) := by
  haveI := hE.G_prob
  haveI := hE.F_prob
  obtain ⟨hΘ₁_meas, hΘ₁_sub, hIC⟩ := hΘ₁_feas
  have hF_nn : 0 ≤ E.F.real (accSet E Θ₁) := ENNReal.toReal_nonneg
  have hm₁_pos : 0 < ∫ θ in Θ₁, E.u θ ∂E.G := by
    by_contra hle; push_neg at hle
    have hJ_le : E.J Θ₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hF_nn
    linarith
  have hm₁_id_pos : 0 < ∫ θ in Θ₁, θ ∂E.G := by
    rwa [← setIntegral_u_eq_id E h5.1 hΘ₁_meas hΘ₁_sub]
  have hΘ₁_ne : Θ₁ ≠ ∅ := by
    intro heq; subst heq; simp at hm₁_id_pos
  have hIC' : ∫ θ in stateSpace \ Θ₁, θ ∂E.G ≤ 0 := by
    rw [← setIntegral_u_eq_id E h5.1 (measurableSet_stateSpace.diff hΘ₁_meas) diff_subset]
    exact hIC hΘ₁_ne
  have hm_neg1 : ∫ θ in thresholdSet (-1), θ ∂E.G ≤ ∫ θ in Θ₁, θ ∂E.G := by
    have h_ts : thresholdSet (-1) = stateSpace := by
      ext θ; exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
    rw [h_ts, setIntegral_stateSpace_id E hE, priorMean_split E hE hΘ₁_meas hΘ₁_sub]
    linarith
  have hm_zero : ∫ θ in Θ₁, θ ∂E.G ≤ ∫ θ in thresholdSet 0, θ ∂E.G := by
    have h_int := integrable_id_G E hE
    have h_split1 := setIntegral_inter_diff E (measurableSet_thresholdSet 0) hΘ₁_meas h_int
    have h_split2 := setIntegral_inter_diff E hΘ₁_meas (measurableSet_thresholdSet 0) h_int
    rw [inter_comm Θ₁ (thresholdSet 0)] at h_split2
    have h_nn : 0 ≤ ∫ θ in thresholdSet 0 \ Θ₁, θ ∂E.G :=
      setIntegral_nonneg ((measurableSet_thresholdSet 0).diff hΘ₁_meas) fun θ hθ => hθ.1.2
    have h_np : ∫ θ in Θ₁ \ thresholdSet 0, θ ∂E.G ≤ 0 :=
      setIntegral_nonpos (hΘ₁_meas.diff (measurableSet_thresholdSet 0)) fun θ hθ => by
        by_contra h_pos; push_neg at h_pos
        exact hθ.2 ⟨hΘ₁_sub hθ.1, h_pos.le⟩
    linarith
  have hm_mem : (∫ θ in Θ₁, θ ∂E.G) ∈
      Icc (∫ θ in thresholdSet (-1), θ ∂E.G) (∫ θ in thresholdSet 0, θ ∂E.G) :=
    ⟨hm_neg1, hm_zero⟩
  obtain ⟨t, ht_mem, hm_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    (thresholdSet_mean_continuous E hE).continuousOn hm_mem
  dsimp only at hm_eq
  have ht_nonpos : t ≤ 0 := ht_mem.2
  have h_int := integrable_id_G E hE
  have hD_eq : ∫ θ in thresholdSet t \ Θ₁, (θ - t) ∂E.G +
      ∫ θ in Θ₁ \ thresholdSet t, (t - θ) ∂E.G =
      (-t) * (E.G.real (thresholdSet t) - E.G.real Θ₁) := by
    have h1 : ∫ θ in thresholdSet t \ Θ₁, (θ - t) ∂E.G =
        ∫ θ in thresholdSet t \ Θ₁, θ ∂E.G - t * E.G.real (thresholdSet t \ Θ₁) := by
      rw [integral_sub h_int.integrableOn (integrable_const t).integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ θ in Θ₁ \ thresholdSet t, (t - θ) ∂E.G =
        t * E.G.real (Θ₁ \ thresholdSet t) - ∫ θ in Θ₁ \ thresholdSet t, θ ∂E.G := by
      rw [integral_sub (integrable_const t).integrableOn h_int.integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm]
    have h_m1 := setIntegral_inter_diff E (measurableSet_thresholdSet t) hΘ₁_meas h_int
    have h_m2 := setIntegral_inter_diff E hΘ₁_meas (measurableSet_thresholdSet t) h_int
    rw [inter_comm Θ₁ (thresholdSet t)] at h_m2
    have h_g1 := measureReal_inter_diff E (measurableSet_thresholdSet t) hΘ₁_meas
    have h_g2 := measureReal_inter_diff E hΘ₁_meas (measurableSet_thresholdSet t)
    rw [inter_comm Θ₁ (thresholdSet t)] at h_g2
    have hg_diff : E.G.real (thresholdSet t) - E.G.real Θ₁ =
        E.G.real (thresholdSet t \ Θ₁) - E.G.real (Θ₁ \ thresholdSet t) := by linarith
    have hm_diff : ∫ θ in thresholdSet t \ Θ₁, θ ∂E.G - ∫ θ in Θ₁ \ thresholdSet t, θ ∂E.G = 0 := by linarith
    rw [h1, h2, hg_diff]
    linarith [hm_diff]
  have hD_nn : 0 ≤ ∫ θ in thresholdSet t \ Θ₁, (θ - t) ∂E.G +
      ∫ θ in Θ₁ \ thresholdSet t, (t - θ) ∂E.G := by
    have h_nn1 : 0 ≤ ∫ θ in thresholdSet t \ Θ₁, (θ - t) ∂E.G :=
      setIntegral_nonneg ((measurableSet_thresholdSet t).diff hΘ₁_meas) fun θ hθ => sub_nonneg.mpr hθ.1.2
    have h_nn2 : 0 ≤ ∫ θ in Θ₁ \ thresholdSet t, (t - θ) ∂E.G :=
      setIntegral_nonneg (hΘ₁_meas.diff (measurableSet_thresholdSet t)) fun θ hθ => by
        have h_lt : θ < t := by
          by_contra h_ge; push_neg at h_ge
          exact hθ.2 ⟨hΘ₁_sub hθ.1, h_ge⟩
        linarith
    linarith
  have hg_le : E.G.real Θ₁ ≤ E.G.real (thresholdSet t) := by
    rcases eq_or_lt_of_le ht_nonpos with rfl | ht_neg
    · have hD0 : ∫ θ in thresholdSet 0 \ Θ₁, (θ - 0) ∂E.G +
          ∫ θ in Θ₁ \ thresholdSet 0, (0 - θ) ∂E.G = 0 := by linarith
      have h_sd := thresholdSet_symmDiff_null_of_zero_int E hE hΘ₁_meas hΘ₁_sub hD0
      exact (measureReal_eq_of_symmDiff_null E hΘ₁_meas (measurableSet_thresholdSet 0) h_sd).le
    · have h_pos : 0 < -t := neg_pos.mpr ht_neg
      have h_prod : 0 ≤ (-t) * (E.G.real (thresholdSet t) - E.G.real Θ₁) := by linarith
      have h_diff := nonneg_of_mul_nonneg_right h_prod h_pos
      linarith
  have h_acc_sub : accSet E Θ₁ ⊆ accSet E (thresholdSet t) := by
    intro l ⟨hl, hv⟩
    refine ⟨hl, ?_⟩
    rw [setIntegral_v_eq E hE h5 (measurableSet_thresholdSet t) (thresholdSet_sub t) hl, hm_eq]
    rw [setIntegral_v_eq E hE h5 hΘ₁_meas hΘ₁_sub hl] at hv
    have hl_pos : 0 < l := h5.2.2 l hl
    nlinarith
  have hJ_le : E.J Θ₁ ≤ E.J (thresholdSet t) := by
    dsimp only [Env.J]
    rw [setIntegral_u_eq_id E h5.1 hΘ₁_meas hΘ₁_sub,
      setIntegral_u_eq_id E h5.1 (measurableSet_thresholdSet t) (thresholdSet_sub t), hm_eq]
    exact mul_le_mul_of_nonneg_left (measureReal_mono h_acc_sub) hm₁_id_pos.le
  refine ⟨t, ht_mem, hm_eq, hg_le, hJ_le, fun h_geq => ?_⟩
  have hD0 : ∫ θ in thresholdSet t \ Θ₁, (θ - t) ∂E.G +
      ∫ θ in Θ₁ \ thresholdSet t, (t - θ) ∂E.G = 0 := by
    rw [hD_eq, h_geq]; ring
  exact thresholdSet_symmDiff_null_of_zero_int E hE hΘ₁_meas hΘ₁_sub hD0

private lemma exists_positive_J_when_Ioi_pos (E : Env) (hE : E.Standing) (h5 : E.IsSec5)
    (hFpos : 0 < E.F (Ici (priorMean E.G))) (hGIoi : 0 < E.G (Ioi 0)) :
    ∃ t ∈ Icc (-1 : ℝ) 0, E.PStarFeasible (thresholdSet t) ∧ 0 < E.J (thresholdSet t) := by
  haveI := hE.G_prob
  haveI := hE.F_prob
  have hm0_pos : 0 < ∫ θ in thresholdSet 0, θ ∂E.G := by
    have h_ae_mem : ∀ᵐ θ ∂(E.G.restrict (Ioi 0)), θ ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    have h_int_pos : 0 < ∫ θ in Ioi 0, θ ∂E.G := by
      have h_int_Ioi : IntegrableOn (fun θ : ℝ => θ) (Ioi 0) E.G := (integrable_id_G E hE).integrableOn
      have h_nn : 0 ≤ ∫ θ in Ioi 0, θ ∂E.G :=
        setIntegral_nonneg measurableSet_Ioi fun θ hθ => hθ.le
      rcases eq_or_lt_of_le h_nn with h0 | hpos
      · exfalso
        have hae0 : ∀ᵐ θ ∂(E.G.restrict (Ioi 0)), θ = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (by filter_upwards [h_ae_mem] with θ hθ; exact hθ.le) h_int_Ioi).mp h0.symm
        have h_inter := measure_restrict_ne_zero E measurable_id hae0
        have h_sub : Ioi (0 : ℝ) ⊆ Ioi 0 ∩ {θ : ℝ | θ ≠ 0} := fun θ hθ => ⟨hθ, ne_of_gt hθ⟩
        exact hGIoi.ne' (measure_mono_null h_sub h_inter)
      · exact hpos
    have h_compl_ss : E.G (Ioi 0 \ thresholdSet 0) = 0 := by
      have h_sub : Ioi 0 \ thresholdSet 0 ⊆ stateSpaceᶜ := fun θ ⟨(hgt : 0 < θ), hnot⟩ hss =>
        hnot ⟨hss, hgt.le⟩
      exact measure_mono_null h_sub hE.G_supp
    have h_diff_0 : E.G (thresholdSet 0 \ Ioi 0) = 0 := by
      have h_sub : thresholdSet 0 \ Ioi 0 ⊆ {0} := fun θ ⟨⟨_, hge⟩, hnot⟩ =>
        le_antisymm (not_lt.mp hnot) hge
      exact measure_mono_null h_sub (null_singleton E hE 0)
    have h_eq : ∫ θ in thresholdSet 0, θ ∂E.G = ∫ θ in Ioi 0, θ ∂E.G := by
      have h_int := integrable_id_G E hE
      have h1 := setIntegral_inter_diff E (measurableSet_thresholdSet 0) (measurableSet_Ioi (a := (0 : ℝ))) h_int
      rw [Measure.restrict_eq_zero.mpr h_diff_0, integral_zero_measure, add_zero] at h1
      have h2 := setIntegral_inter_diff E (measurableSet_Ioi (a := (0 : ℝ))) (measurableSet_thresholdSet 0) h_int
      rw [Measure.restrict_eq_zero.mpr h_compl_ss, integral_zero_measure, add_zero, inter_comm] at h2
      rw [h1, h2]
    linarith
  by_cases h_pm : 0 < priorMean E.G
  · refine ⟨-1, ⟨le_rfl, by norm_num⟩, thresholdSet_feasible_of_nonpos E hE h5 (by norm_num), ?_⟩
    have h_ts : thresholdSet (-1) = stateSpace := by
      ext θ; exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
    have hm : ∫ θ in thresholdSet (-1), E.u θ ∂E.G = priorMean E.G := by
      rw [h_ts, setIntegral_u_eq_id E h5.1 measurableSet_stateSpace Subset.rfl, setIntegral_stateSpace_id E hE]
    have hg : E.G.real (thresholdSet (-1)) = 1 := by
      rw [h_ts]
      have h1 : E.G stateSpace + E.G stateSpaceᶜ = 1 := by
        rw [measure_add_measure_compl measurableSet_stateSpace, measure_univ]
      rw [hE.G_supp, add_zero] at h1
      simp [measureReal_def, h1]
    have h_acc : E.Λ ∩ Ici (priorMean E.G) ⊆ accSet E (thresholdSet (-1)) := by
      intro l ⟨hl, hge⟩
      refine ⟨hl, ?_⟩
      rw [setIntegral_v_eq E hE h5 (measurableSet_thresholdSet (-1)) (thresholdSet_sub (-1)) hl, hg, mul_one]
      have hm_id : ∫ θ in thresholdSet (-1), θ ∂E.G = priorMean E.G := by
        rw [← setIntegral_u_eq_id E h5.1 (measurableSet_thresholdSet (-1)) (thresholdSet_sub (-1))]
        exact hm
      have h_le : priorMean E.G ≤ l := hge
      linarith
    have h_F_int_pos : 0 < E.F (E.Λ ∩ Ici (priorMean E.G)) := by
      have h_un : Ici (priorMean E.G) ⊆ (E.Λ ∩ Ici (priorMean E.G)) ∪ E.Λᶜ := by
        intro l hl; by_cases h : l ∈ E.Λ
        · exact Or.inl ⟨h, hl⟩
        · exact Or.inr h
      have h_le : E.F (Ici (priorMean E.G)) ≤ E.F ((E.Λ ∩ Ici (priorMean E.G)) ∪ E.Λᶜ) :=
        measure_mono h_un
      have h_add : E.F ((E.Λ ∩ Ici (priorMean E.G)) ∪ E.Λᶜ) ≤ E.F (E.Λ ∩ Ici (priorMean E.G)) + E.F E.Λᶜ :=
        measure_union_le _ _
      rw [hE.F_supp, add_zero] at h_add
      exact lt_of_lt_of_le hFpos (h_le.trans h_add)
    have h_F_acc_pos : 0 < E.F.real (accSet E (thresholdSet (-1))) :=
      ENNReal.toReal_pos (lt_of_lt_of_le h_F_int_pos (measure_mono h_acc)).ne' (measure_ne_top _ _)
    dsimp only [Env.J]
    rw [hm]
    exact mul_pos h_pm h_F_acc_pos
  · push_neg at h_pm
    have h_ex_eps : ∃ ε : ℝ, 0 < ε ∧ 0 < E.F (E.Λ ∩ Ici ε) := by
      have h_eq_un : E.Λ = ⋃ n : ℕ, E.Λ ∩ Ici (1 / ((n : ℝ) + 1)) := by
        ext l
        simp only [mem_iUnion, mem_inter_iff, mem_Ici]
        constructor
        · intro hl
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h5.2.2 l hl)
          exact ⟨n, hl, hn.le⟩
        · rintro ⟨_, hl, _⟩; exact hl
      have h_pos_all : 0 < E.F E.Λ := by
        have h1 : E.F E.Λ + E.F E.Λᶜ = 1 := by
          rw [measure_add_measure_compl hE.Λ_meas, measure_univ]
        rw [hE.F_supp, add_zero] at h1
        rw [h1]; exact zero_lt_one
      rw [h_eq_un] at h_pos_all
      by_contra h_all0; push_neg at h_all0
      have h0 : ∀ n : ℕ, E.F (E.Λ ∩ Ici (1 / ((n : ℝ) + 1))) = 0 :=
        fun n => nonpos_iff_eq_zero.mp (h_all0 (1 / ((n : ℝ) + 1)) (by positivity))
      have h_null : E.F (⋃ n : ℕ, E.Λ ∩ Ici (1 / ((n : ℝ) + 1))) = 0 := measure_iUnion_null h0
      rw [h_null] at h_pos_all
      exact lt_irrefl 0 h_pos_all
    obtain ⟨ε, hε_pos, hF_eps_pos⟩ := h_ex_eps
    let m : ℝ → ℝ := fun t => ∫ θ in thresholdSet t, θ ∂E.G
    let g : ℝ → ℝ := fun t => E.G.real (thresholdSet t)
    have hm_cont : Continuous m := thresholdSet_mean_continuous E hE
    have hg_cont : Continuous g := thresholdSet_mass_continuous E hE
    have hm_neg1 : m (-1) ≤ 0 := by
      have h_ts : thresholdSet (-1) = stateSpace := by
        ext θ; exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
      have hm_eq : m (-1) = priorMean E.G := by
        dsimp only [m]; rw [h_ts, setIntegral_stateSpace_id E hE]
      linarith
    let S₀ : Set ℝ := {t ∈ Icc (-1 : ℝ) 0 | m t ≤ 0}
    have hS₀_ne : S₀.Nonempty := ⟨-1, ⟨le_rfl, by norm_num⟩, hm_neg1⟩
    have hS₀_bdd : BddAbove S₀ := ⟨0, fun _ h => h.1.2⟩
    let t₀ : ℝ := sSup S₀
    have ht₀_mem : t₀ ∈ Icc (-1 : ℝ) 0 := by
      refine ⟨le_csSup hS₀_bdd ⟨⟨le_rfl, by norm_num⟩, hm_neg1⟩, csSup_le hS₀_ne fun _ h => h.1.2⟩
    have hS₀_closed : IsClosed S₀ :=
      isClosed_Icc.inter (isClosed_le hm_cont continuous_const)
    have ht₀_in : t₀ ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
    have ht₀_lt0 : t₀ < 0 := by
      rcases eq_or_lt_of_le ht₀_mem.2 with heq | hlt
      · exfalso; have := ht₀_in.2; rw [heq] at this; linarith
      · exact hlt
    have hm_gt0 : ∀ t ∈ Ioc t₀ 0, 0 < m t := by
      intro t ht
      by_contra hle; push_neg at hle
      have ht_in : t ∈ S₀ := ⟨⟨ht₀_mem.1.trans ht.1.le, ht.2⟩, hle⟩
      exact absurd (le_csSup hS₀_bdd ht_in) (not_le_of_gt ht.1)
    have hm_t₀ : m t₀ = 0 := by
      have hm_nn : 0 ≤ m t₀ := by
        have h_seq : Filter.Tendsto (fun n : ℕ => t₀ + (-t₀) / ((n : ℝ) + 2)) Filter.atTop (𝓝 t₀) := by
          have h0 : Filter.Tendsto (fun n : ℕ => (-t₀) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.add h0
        have h_pos_seq : ∀ n : ℕ, 0 ≤ m (t₀ + (-t₀) / ((n : ℝ) + 2)) := fun n => by
          refine (hm_gt0 _ ⟨?_, ?_⟩).le
          · have : 0 < (-t₀) / ((n : ℝ) + 2) := div_pos (neg_pos.mpr ht₀_lt0) (by positivity)
            linarith
          · have h_div : (-t₀) / ((n : ℝ) + 2) ≤ -t₀ :=
              div_le_self (neg_pos.mpr ht₀_lt0).le (by linarith)
            linarith
        exact ge_of_tendsto (hm_cont.continuousAt.tendsto.comp h_seq) (Filter.Eventually.of_forall h_pos_seq)
      exact le_antisymm ht₀_in.2 hm_nn
    have hg_t₀_pos : 0 < g t₀ := by
      have h_sub : thresholdSet 0 ⊆ thresholdSet t₀ := fun θ ⟨hss, hge⟩ => ⟨hss, ht₀_mem.2.trans hge⟩
      have h_le : g 0 ≤ g t₀ := measureReal_mono h_sub
      have h_g0_pos : 0 < g 0 := by
        by_contra hle; push_neg at hle
        have h0 : g 0 = 0 := le_antisymm hle ENNReal.toReal_nonneg
        have hG0 : E.G (thresholdSet 0) = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
        rw [Measure.restrict_eq_zero.mpr hG0, integral_zero_measure] at hm0_pos
        linarith
      linarith
    have h_ratio_tend : Filter.Tendsto (fun t => m t / g t) (𝓝 t₀) (𝓝 0) := by
      have h : Filter.Tendsto (fun t => m t / g t) (𝓝 t₀) (𝓝 (m t₀ / g t₀)) :=
        hm_cont.continuousAt.div hg_cont.continuousAt hg_t₀_pos.ne'
      rw [hm_t₀, zero_div] at h
      exact h
    have h_ev : ∀ᶠ t in 𝓝 t₀, m t / g t < ε ∧ 0 < g t :=
      ((tendsto_order.1 h_ratio_tend).2 ε hε_pos).and
        ((tendsto_order.1 hg_cont.continuousAt.tendsto).1 0 hg_t₀_pos)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp h_ev
    let t : ℝ := t₀ + min ((-t₀) / 2) (δ / 2)
    have ht_gt : t₀ < t := by
      have : 0 < min ((-t₀) / 2) (δ / 2) := lt_min (by linarith) (by linarith)
      linarith
    have ht_le0 : t ≤ 0 := by
      have : min ((-t₀) / 2) (δ / 2) ≤ (-t₀) / 2 := min_le_left _ _
      linarith
    have ht_ball : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : min ((-t₀) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      linarith
    obtain ⟨h_ratio_lt, h_gt_pos⟩ := hδ_ball ht_ball
    have hm_t_pos : 0 < m t := hm_gt0 t ⟨ht_gt, ht_le0⟩
    have h_acc : E.Λ ∩ Ici ε ⊆ accSet E (thresholdSet t) := by
      intro l ⟨hl, hl_ge⟩
      refine ⟨hl, ?_⟩
      rw [setIntegral_v_eq E hE h5 (measurableSet_thresholdSet t) (thresholdSet_sub t) hl]
      have h_le_l : m t / g t ≤ l := h_ratio_lt.le.trans hl_ge
      have := (div_le_iff₀ h_gt_pos).mp h_le_l
      linarith
    have hF_acc_pos : 0 < E.F.real (accSet E (thresholdSet t)) :=
      ENNReal.toReal_pos (lt_of_lt_of_le hF_eps_pos (measure_mono h_acc)).ne' (measure_ne_top _ _)
    refine ⟨t, ⟨ht₀_mem.1.trans ht_gt.le, ht_le0⟩,
      thresholdSet_feasible_of_nonpos E hE h5 ht_le0, ?_⟩
    dsimp only [Env.J]
    rw [setIntegral_u_eq_id E h5.1 (measurableSet_thresholdSet t) (thresholdSet_sub t)]
    exact mul_pos hm_t_pos hF_acc_pos

private lemma exists_threshold_opt_when_Ioi_pos (E : Env) (hE : E.Standing) (h5 : E.IsSec5)
    (hFpos : 0 < E.F (Ici (priorMean E.G))) (hGIoi : 0 < E.G (Ioi 0)) :
    ∃ t_opt ∈ Icc (-1 : ℝ) 1, E.PStarFeasible (thresholdSet t_opt) ∧
      0 < E.J (thresholdSet t_opt) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, E.PStarFeasible (thresholdSet t) → E.J (thresholdSet t) ≤ E.J (thresholdSet t_opt) := by
  haveI := hE.G_prob
  haveI := hE.F_prob
  let m : ℝ → ℝ := fun t => ∫ θ in thresholdSet t, θ ∂E.G
  let g : ℝ → ℝ := fun t => E.G.real (thresholdSet t)
  have hm_cont : Continuous m := thresholdSet_mean_continuous E hE
  have hg_cont : Continuous g := thresholdSet_mass_continuous E hE
  let K : Set ℝ := {t ∈ Icc (-1 : ℝ) 1 | E.PStarFeasible (thresholdSet t)}
  have hK_eq : K = {t ∈ Icc (-1 : ℝ) 1 | priorMean E.G ≤ m t} := by
    ext t
    simp only [K, mem_setOf_eq, and_congr_right_iff]
    intro ht
    constructor
    · intro ⟨_, _, hIC⟩
      have h_ne : thresholdSet t ≠ ∅ := by
        intro h_emp
        have h_in : t ∈ thresholdSet t := ⟨ht, mem_Ici.mpr le_rfl⟩
        rw [h_emp] at h_in; exact h_in
      have h1 := hIC h_ne
      rw [setIntegral_u_eq_id E h5.1 (measurableSet_stateSpace.diff (measurableSet_thresholdSet t)) diff_subset] at h1
      rw [priorMean_split E hE (measurableSet_thresholdSet t) (thresholdSet_sub t)]
      linarith
    · intro hm_le
      refine ⟨measurableSet_thresholdSet t, thresholdSet_sub t, fun _ => ?_⟩
      rw [setIntegral_u_eq_id E h5.1 (measurableSet_stateSpace.diff (measurableSet_thresholdSet t)) diff_subset]
      rw [priorMean_split E hE (measurableSet_thresholdSet t) (thresholdSet_sub t)] at hm_le
      linarith
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    exact isCompact_Icc.inter_right (isClosed_le continuous_const hm_cont)
  obtain ⟨t_init, ht_init_mem, ht_init_feas, ht_init_pos⟩ := exists_positive_J_when_Ioi_pos E hE h5 hFpos hGIoi
  have hK_ne : K.Nonempty := ⟨t_init, ⟨ht_init_mem.1, ht_init_mem.2.trans (by norm_num)⟩, ht_init_feas⟩
  let vals : Set ℝ := (fun t => E.J (thresholdSet t)) '' K
  have h_vals_ne : vals.Nonempty := hK_ne.image _
  have h_vals_bdd : BddAbove vals := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp only [Env.J]
    rw [setIntegral_u_eq_id E h5.1 (measurableSet_thresholdSet t) (thresholdSet_sub t)]
    have hm_le : |m t| ≤ 1 := by
      calc |∫ θ in thresholdSet t, θ ∂E.G|
          ≤ ∫ θ in thresholdSet t, |θ| ∂E.G := abs_integral_le_integral_abs
        _ ≤ ∫ θ in thresholdSet t, (1 : ℝ) ∂E.G := by
          refine setIntegral_mono_on (integrable_id_G E hE).abs.integrableOn (integrable_const 1).integrableOn
            (measurableSet_thresholdSet t) fun θ hθ => abs_le.mpr hθ.1
        _ = g t := by rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ 1 := measureReal_le_one
    have hF_le : E.F.real (accSet E (thresholdSet t)) ≤ 1 := measureReal_le_one
    have hF_nn : 0 ≤ E.F.real (accSet E (thresholdSet t)) := ENNReal.toReal_nonneg
    calc m t * E.F.real (accSet E (thresholdSet t))
        ≤ |m t| * E.F.real (accSet E (thresholdSet t)) := mul_le_mul_of_nonneg_right (le_abs_self _) hF_nn
      _ ≤ 1 * 1 := mul_le_mul hm_le hF_le hF_nn zero_le_one
      _ = 1 := one_mul 1
  let M : ℝ := sSup vals
  have ht_init_K : t_init ∈ K := ⟨⟨ht_init_mem.1, ht_init_mem.2.trans (by norm_num)⟩, ht_init_feas⟩
  have hM_pos : 0 < M := lt_of_lt_of_le ht_init_pos (le_csSup h_vals_bdd ⟨t_init, ht_init_K, rfl⟩)
  have h_seq_ex : ∀ n : ℕ, ∃ t ∈ K, M - 1 / ((n : ℝ) + 1) < E.J (thresholdSet t) := fun n => by
    have h_lt : M - 1 / ((n : ℝ) + 1) < M := sub_lt_self M (by positivity)
    obtain ⟨v, ⟨t, htK, rfl⟩, hv⟩ := exists_lt_of_lt_csSup h_vals_ne h_lt
    exact ⟨t, htK, hv⟩
  choose seq hseq_K hseq_gt using h_seq_ex
  obtain ⟨t_opt, ht_opt_K, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hseq_K
  have hJ_sub_tend : Filter.Tendsto (fun n => E.J (thresholdSet (seq (φ n)))) Filter.atTop (𝓝 M) := by
    have h0 : Filter.Tendsto (fun n : ℕ => M - 1 / (((φ n : ℕ) : ℝ) + 1)) Filter.atTop (𝓝 M) := by
      have h_inv : Filter.Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
      simpa using tendsto_const_nhds.sub h_inv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
      (fun n => (hseq_gt (φ n)).le)
      (fun n => le_csSup h_vals_bdd ⟨seq (φ n), hseq_K (φ n), rfl⟩)
  let A_seq : ℕ → Set ℝ := fun n => accSet E (thresholdSet (seq (φ n)))
  let B_seq : ℕ → Set ℝ := fun k => ⋃ n ≥ k, A_seq n
  have hA_meas : ∀ n, MeasurableSet (A_seq n) := fun n =>
    measurableSet_accSet E hE h5 (measurableSet_thresholdSet _) (thresholdSet_sub _)
  have hB_meas : ∀ k, MeasurableSet (B_seq k) := fun k =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hA_meas n
  have hB_anti : Antitone B_seq := fun a b hab l hl => by
    simp only [B_seq, mem_iUnion] at hl ⊢
    obtain ⟨n, hn, hln⟩ := hl
    exact ⟨n, hab.trans hn, hln⟩
  have h_lim_B := tendsto_measure_iInter_atTop (μ := E.F) (fun k => (hB_meas k).nullMeasurableSet)
    hB_anti ⟨0, measure_ne_top _ _⟩
  have h_lim_B_real : Filter.Tendsto (fun k => E.F.real (B_seq k)) Filter.atTop (𝓝 (E.F.real (⋂ k, B_seq k))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h_lim_B
  have h_inter_sub : (⋂ k, B_seq k) ⊆ accSet E (thresholdSet t_opt) := by
    intro l hl
    simp only [mem_iInter, B_seq, mem_iUnion] at hl
    obtain ⟨n₀, _, hn₀⟩ := hl 0
    have hlΛ : l ∈ E.Λ := hn₀.1
    have h_ex_sub : ∀ k : ℕ, ∃ n ≥ k, 0 ≤ l * g (seq (φ n)) - m (seq (φ n)) := by
      intro k
      obtain ⟨n, hn, hln⟩ := hl k
      have hv := hln.2
      rw [setIntegral_v_eq E hE h5 (measurableSet_thresholdSet _) (thresholdSet_sub _) hln.1] at hv
      exact ⟨n, hn, hv⟩
    choose sub_n hsub_ge hsub_nonneg using h_ex_sub
    have h_tend_n : Filter.Tendsto sub_n Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono hsub_ge tendsto_id
    have h_tend_val : Filter.Tendsto (fun k => l * g (seq (φ (sub_n k))) - m (seq (φ (sub_n k))))
        Filter.atTop (𝓝 (l * g t_opt - m t_opt)) :=
      ((tendsto_const_nhds.mul (hg_cont.continuousAt.tendsto.comp (hφ_lim.comp h_tend_n))).sub
        (hm_cont.continuousAt.tendsto.comp (hφ_lim.comp h_tend_n)))
    have h_lim_nn : 0 ≤ l * g t_opt - m t_opt :=
      ge_of_tendsto h_tend_val (Filter.Eventually.of_forall hsub_nonneg)
    refine ⟨hlΛ, ?_⟩
    rwa [setIntegral_v_eq E hE h5 (measurableSet_thresholdSet t_opt) (thresholdSet_sub t_opt) hlΛ]
  have hm_tend : Filter.Tendsto (fun n => m (seq (φ n))) Filter.atTop (𝓝 (m t_opt)) :=
    hm_cont.continuousAt.tendsto.comp hφ_lim
  have h_prod_tend : Filter.Tendsto (fun k => m (seq (φ k)) * E.F.real (B_seq k))
      Filter.atTop (𝓝 (m t_opt * E.F.real (⋂ k, B_seq k))) :=
    hm_tend.mul h_lim_B_real
  have h_ev_nn : ∀ᶠ k in Filter.atTop, 0 ≤ m (seq (φ k)) := by
    filter_upwards [(tendsto_order.1 hJ_sub_tend).1 0 hM_pos] with k hk
    by_contra hlt; push_neg at hlt
    have hJ_np : E.J (thresholdSet (seq (φ k))) ≤ 0 := by
      dsimp only [Env.J]
      rw [setIntegral_u_eq_id E h5.1 (measurableSet_thresholdSet _) (thresholdSet_sub _)]
      exact mul_nonpos_of_nonpos_of_nonneg hlt.le ENNReal.toReal_nonneg
    exact not_lt_of_ge hJ_np hk
  have h_ev_le : ∀ᶠ k in Filter.atTop,
      E.J (thresholdSet (seq (φ k))) ≤ m (seq (φ k)) * E.F.real (B_seq k) := by
    filter_upwards [h_ev_nn] with k hk
    dsimp only [Env.J]
    rw [setIntegral_u_eq_id E h5.1 (measurableSet_thresholdSet _) (thresholdSet_sub _)]
    change m (seq (φ k)) * E.F.real (A_seq k) ≤ m (seq (φ k)) * E.F.real (B_seq k)
    refine mul_le_mul_of_nonneg_left (measureReal_mono (fun l hl => ?_) (measure_ne_top _ _)) hk
    simp only [B_seq, mem_iUnion]
    exact ⟨k, le_rfl, hl⟩
  have hM_le1 : M ≤ m t_opt * E.F.real (⋂ k, B_seq k) :=
    le_of_tendsto_of_tendsto hJ_sub_tend h_prod_tend h_ev_le
  have hm_opt_nn : 0 ≤ m t_opt := ge_of_tendsto hm_tend h_ev_nn
  have hM_le_opt : M ≤ E.J (thresholdSet t_opt) := by
    calc M ≤ m t_opt * E.F.real (⋂ k, B_seq k) := hM_le1
      _ ≤ m t_opt * E.F.real (accSet E (thresholdSet t_opt)) :=
        mul_le_mul_of_nonneg_left (measureReal_mono h_inter_sub) hm_opt_nn
      _ = E.J (thresholdSet t_opt) := by
        dsimp only [Env.J]
        rw [setIntegral_u_eq_id E h5.1 (measurableSet_thresholdSet t_opt) (thresholdSet_sub t_opt)]
        rfl
  refine ⟨t_opt, ht_opt_K.1, ht_opt_K.2, lt_of_lt_of_le hM_pos hM_le_opt, fun t ht hfeas => ?_⟩
  exact (le_csSup h_vals_bdd ⟨t, ⟨ht, hfeas⟩, rfl⟩).trans hM_le_opt

private lemma integral_Ico_threshold_eq_zero_null (E : Env) (hE : E.Standing)
    {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    (h_int0 : ∫ θ in thresholdSet b, θ ∂E.G = ∫ θ in thresholdSet a, θ ∂E.G) :
    E.G.real (thresholdSet a) = E.G.real (thresholdSet b) := by
  haveI := hE.G_prob
  have h_sub : thresholdSet b ⊆ thresholdSet a := fun θ ⟨hss, hge⟩ => ⟨hss, hab.trans hge⟩
  have h_diff_eq : thresholdSet a \ thresholdSet b = stateSpace ∩ Ico a b := by
    ext θ; simp only [mem_diff, thresholdSet, mem_inter_iff, mem_Ici, mem_Ico]
    constructor
    · rintro ⟨⟨hss, ha⟩, hnot⟩; exact ⟨hss, ha, lt_of_not_ge fun h => hnot ⟨hss, h⟩⟩
    · rintro ⟨hss, ha, hlt⟩; exact ⟨⟨hss, ha⟩, fun h => not_le_of_gt hlt h.2⟩
  have h_int := integrable_id_G E hE
  have h_split : ∫ θ in thresholdSet a, θ ∂E.G =
      ∫ θ in thresholdSet b, θ ∂E.G + ∫ θ in thresholdSet a \ thresholdSet b, θ ∂E.G := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left (fun _ h => h))
      ((measurableSet_thresholdSet a).diff (measurableSet_thresholdSet b))
      h_int.integrableOn h_int.integrableOn, union_sdiff_cancel h_sub]
  have h_diff_int0 : ∫ θ in thresholdSet a \ thresholdSet b, θ ∂E.G = 0 := by linarith
  have h_neg_int0 : ∫ θ in thresholdSet a \ thresholdSet b, (-θ) ∂E.G = 0 := by
    rw [integral_neg, h_diff_int0, neg_zero]
  have hae0 : ∀ᵐ θ ∂(E.G.restrict (thresholdSet a \ thresholdSet b)), (-θ) = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ h_int.neg.integrableOn).mp h_neg_int0
    filter_upwards [ae_restrict_mem ((measurableSet_thresholdSet a).diff (measurableSet_thresholdSet b))]
      with θ hθ
    rw [h_diff_eq] at hθ
    exact neg_nonneg.mpr (hθ.2.2.trans hb).le
  have h_null : E.G (thresholdSet a \ thresholdSet b) = 0 := by
    have h_inter := measure_restrict_ne_zero E measurable_id.neg hae0
    have h_s : thresholdSet a \ thresholdSet b ⊆ (thresholdSet a \ thresholdSet b) ∩ {θ : ℝ | -θ ≠ 0} := by
      intro θ hθ
      have hθ' := hθ
      rw [h_diff_eq] at hθ'
      exact ⟨hθ, neg_ne_zero.mpr (ne_of_lt (hθ'.2.2.trans hb))⟩
    exact measure_mono_null h_s h_inter
  rw [← union_sdiff_cancel h_sub, measureReal_union (disjoint_sdiff_self_right.mono_left fun _ h => h)
    ((measurableSet_thresholdSet a).diff (measurableSet_thresholdSet b))]
  simp [measureReal_def, h_null]

end

theorem solution (E : Env) (hE : E.Standing) (h5 : E.IsSec5) :
    (E.F (Ici (priorMean E.G)) = 0 →
      E.SolvesPStar ∅ ∧ ∀ Θ₁, E.PStarFeasible Θ₁ → 0 < E.G Θ₁ →
        E.F {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} = 0) ∧
    (0 < E.F (Ici (priorMean E.G)) →
      (∃ Θ₁, E.SolvesPStar Θ₁) ∧
        ∀ Θ₁, E.SolvesPStar Θ₁ → ∃ t ∈ stateSpace, E.G (symmDiff Θ₁ (thresholdSet t)) = 0) := by
  haveI := hE.G_prob
  haveI := hE.F_prob
  constructor
  · intro hF0
    have h_pm_pos : 0 < priorMean E.G := by
      by_contra hle; push_neg at hle
      have h_sub : E.Λ ⊆ Ici (priorMean E.G) :=
        fun l hl => hle.trans (h5.2.2 l hl).le
      have hF_lam : E.F E.Λ = 0 := measure_mono_null h_sub hF0
      have h1 : E.F E.Λ + E.F E.Λᶜ = 1 := by
        rw [measure_add_measure_compl hE.Λ_meas, measure_univ]
      rw [hF_lam, hE.F_supp, zero_add] at h1
      exact zero_ne_one h1
    have h_acc0 : ∀ Θ₁, E.PStarFeasible Θ₁ → 0 < E.G Θ₁ →
        E.F {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} = 0 := by
      intro Θ₁ ⟨hΘ₁_meas, hΘ₁_sub, hIC⟩ hG_pos
      have hΘ₁_ne : Θ₁ ≠ ∅ := by intro h; subst h; simp at hG_pos
      have hIC' : ∫ θ in stateSpace \ Θ₁, θ ∂E.G ≤ 0 := by
        rw [← setIntegral_u_eq_id E h5.1 (measurableSet_stateSpace.diff hΘ₁_meas) diff_subset]
        exact hIC hΘ₁_ne
      have hm_ge : priorMean E.G ≤ ∫ θ in Θ₁, θ ∂E.G := by
        rw [priorMean_split E hE hΘ₁_meas hΘ₁_sub]; linarith
      have h_sub : {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} ⊆
          Ici (priorMean E.G) := by
        intro l ⟨hl, hv⟩
        rw [setIntegral_v_eq E hE h5 hΘ₁_meas hΘ₁_sub hl] at hv
        have hl_pos : 0 < l := h5.2.2 l hl
        have hG_le : E.G.real Θ₁ ≤ 1 := measureReal_le_one
        have h_mul : l * E.G.real Θ₁ ≤ l := by nlinarith
        change priorMean E.G ≤ l
        linarith
      exact measure_mono_null h_sub hF0
    refine ⟨⟨⟨MeasurableSet.empty, empty_subset _, fun h => (h rfl).elim⟩, fun Θ₁ hfeas => ?_⟩, h_acc0⟩
    have hJ0 : E.J ∅ = 0 := by simp [Env.J]
    rw [hJ0]
    by_cases hG0 : E.G Θ₁ = 0
    · dsimp only [Env.J]
      rw [Measure.restrict_eq_zero.mpr hG0, integral_zero_measure, zero_mul]
    · have hG_pos : 0 < E.G Θ₁ := pos_iff_ne_zero.mpr hG0
      have hF_acc := h_acc0 Θ₁ hfeas hG_pos
      dsimp only [Env.J]
      simp [measureReal_def, hF_acc]
  · intro hFpos
    by_cases hGIoi : E.G (Ioi 0) = 0
    · have h_J_le0 : ∀ Θ₁, E.PStarFeasible Θ₁ → (0 < E.G Θ₁ → E.J Θ₁ < 0) ∧ E.J Θ₁ ≤ 0 := by
        intro Θ₁ ⟨hΘ₁_meas, hΘ₁_sub, _⟩
        by_cases hG0 : E.G Θ₁ = 0
        · refine ⟨fun h => absurd hG0 h.ne', ?_⟩
          dsimp only [Env.J]
          rw [Measure.restrict_eq_zero.mpr hG0, integral_zero_measure, zero_mul]
        · have hG_pos : 0 < E.G Θ₁ := pos_iff_ne_zero.mpr hG0
          have h_null_ge0 : E.G (Ici (0 : ℝ)) = 0 := by
            have h_un : Ici (0 : ℝ) = {0} ∪ Ioi 0 := by
              ext θ; simp [le_iff_lt_or_eq, or_comm, eq_comm]
            rw [h_un]
            exact measure_union_null (null_singleton E hE 0) hGIoi
          have h_null_diff : E.G (Θ₁ \ Iio 0) = 0 :=
            measure_mono_null (fun θ hθ => show (0 : ℝ) ≤ θ from not_lt.mp hθ.2) h_null_ge0
          have hm_neg : ∫ θ in Θ₁, θ ∂E.G < 0 := by
            have h_int := integrable_id_G E hE
            have h_split := setIntegral_inter_diff E hΘ₁_meas (measurableSet_Iio (a := (0 : ℝ))) h_int
            rw [Measure.restrict_eq_zero.mpr h_null_diff, integral_zero_measure, add_zero] at h_split
            have h_np : ∫ θ in Θ₁, θ ∂E.G ≤ 0 := by
              rw [h_split]
              exact setIntegral_nonpos (hΘ₁_meas.inter measurableSet_Iio) fun θ hθ => hθ.2.le
            rcases eq_or_lt_of_le h_np with h0 | hlt
            · exfalso
              have h_neg_int0 : ∫ θ in Θ₁ ∩ Iio 0, (-θ) ∂E.G = 0 := by
                rw [integral_neg, ← h_split, h0, neg_zero]
              have hae0 : ∀ᵐ θ ∂(E.G.restrict (Θ₁ ∩ Iio 0)), (-θ) = 0 := by
                refine (integral_eq_zero_iff_of_nonneg_ae ?_ h_int.neg.integrableOn).mp h_neg_int0
                filter_upwards [ae_restrict_mem (hΘ₁_meas.inter measurableSet_Iio)] with θ hθ
                exact neg_nonneg.mpr hθ.2.le
              have h_inter := measure_restrict_ne_zero E measurable_id.neg hae0
              have h_s : Θ₁ ∩ Iio 0 ⊆ (Θ₁ ∩ Iio 0) ∩ {θ : ℝ | -θ ≠ 0} :=
                fun θ hθ => ⟨hθ, neg_ne_zero.mpr (ne_of_lt hθ.2)⟩
              have h_null1 : E.G (Θ₁ ∩ Iio 0) = 0 := measure_mono_null h_s h_inter
              have h_tot : E.G Θ₁ = 0 := by
                rw [← inter_union_diff Θ₁ (Iio 0)]
                exact measure_union_null h_null1 h_null_diff
              exact hG_pos.ne' h_tot
            · exact hlt
          have h_acc_eq : E.Λ ⊆ accSet E Θ₁ := by
            intro l hl
            refine ⟨hl, ?_⟩
            rw [setIntegral_v_eq E hE h5 hΘ₁_meas hΘ₁_sub hl]
            have hl_pos : 0 < l := h5.2.2 l hl
            have hg_nn : 0 ≤ E.G.real Θ₁ := ENNReal.toReal_nonneg
            nlinarith
          have hF_acc : E.F (accSet E Θ₁) = 1 := by
            have h1 : E.F E.Λ + E.F E.Λᶜ = 1 := by
              rw [measure_add_measure_compl hE.Λ_meas, measure_univ]
            rw [hE.F_supp, add_zero] at h1
            have hle : 1 ≤ E.F (accSet E Θ₁) := h1 ▸ measure_mono h_acc_eq
            exact le_antisymm (le_trans (measure_mono (subset_univ _)) measure_univ.le) hle
          have hJ_lt : E.J Θ₁ < 0 := by
            dsimp only [Env.J]
            rw [setIntegral_u_eq_id E h5.1 hΘ₁_meas hΘ₁_sub]
            change (∫ θ in Θ₁, θ ∂E.G) * E.F.real (accSet E Θ₁) < 0
            rw [measureReal_def, hF_acc, ENNReal.toReal_one, mul_one]
            exact hm_neg
          exact ⟨fun _ => hJ_lt, hJ_lt.le⟩
      have h_emp_sol : E.SolvesPStar ∅ := by
        refine ⟨⟨MeasurableSet.empty, empty_subset _, fun h => (h rfl).elim⟩, fun Θ₁ hfeas => ?_⟩
        rw [show E.J ∅ = 0 by simp [Env.J]]
        exact (h_J_le0 Θ₁ hfeas).2
      refine ⟨⟨∅, h_emp_sol⟩, fun Θ₁ hSol => ?_⟩
      have hJ_ge0 : 0 ≤ E.J Θ₁ := by
        have h := hSol.2 ∅ h_emp_sol.1
        simpa [Env.J] using h
      have hG0 : E.G Θ₁ = 0 := by
        by_contra hne
        exact not_le_of_gt ((h_J_le0 Θ₁ hSol.1).1 (pos_iff_ne_zero.mpr hne)) hJ_ge0
      refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      have h_ts1 : thresholdSet 1 ⊆ {1} := by
        intro θ ⟨hss, hge⟩; exact le_antisymm hss.2 hge
      have hG_ts1 : E.G (thresholdSet 1) = 0 :=
        measure_mono_null h_ts1 (null_singleton E hE 1)
      rw [symmDiff_def]
      exact measure_union_null (measure_mono_null diff_subset hG0) (measure_mono_null diff_subset hG_ts1)
    · have hGIoi_pos : 0 < E.G (Ioi 0) := pos_iff_ne_zero.mpr hGIoi
      obtain ⟨t_opt, ht_opt_ss, ht_opt_feas, ht_opt_pos, ht_opt_max⟩ :=
        exists_threshold_opt_when_Ioi_pos E hE h5 hFpos hGIoi_pos
      have h_opt_sol : E.SolvesPStar (thresholdSet t_opt) := by
        refine ⟨ht_opt_feas, fun Θ₁ hfeas => ?_⟩
        by_cases hJ_pos : 0 < E.J Θ₁
        · obtain ⟨t, ht_mem, _, _, hJ_le, _⟩ := threshold_comparison E hE h5 hfeas hJ_pos
          have ht_ss : t ∈ Icc (-1 : ℝ) 1 := ⟨ht_mem.1, ht_mem.2.trans (by norm_num)⟩
          exact hJ_le.trans (ht_opt_max t ht_ss (thresholdSet_feasible_of_nonpos E hE h5 ht_mem.2))
        · push_neg at hJ_pos
          exact hJ_pos.trans ht_opt_pos.le
      refine ⟨⟨thresholdSet t_opt, h_opt_sol⟩, fun Θ₁ hSol => ?_⟩
      have hJ_pos : 0 < E.J Θ₁ := lt_of_lt_of_le ht_opt_pos (hSol.2 _ h_opt_sol.1)
      obtain ⟨t, ht_mem, hm_eq, hg_le, _, h_sd_eq⟩ := threshold_comparison E hE h5 hSol.1 hJ_pos
      have ht_ss : t ∈ stateSpace := ⟨ht_mem.1, ht_mem.2.trans (by norm_num)⟩
      rcases eq_or_lt_of_le hg_le with h_eq | h_lt
      · exact ⟨t, ht_ss, h_sd_eq h_eq⟩
      · exfalso
        let m : ℝ → ℝ := fun s => ∫ θ in thresholdSet s, θ ∂E.G
        let g : ℝ → ℝ := fun s => E.G.real (thresholdSet s)
        have hm_cont : Continuous m := thresholdSet_mean_continuous E hE
        have hg_cont : Continuous g := thresholdSet_mass_continuous E hE
        have ht_lt0 : t < 0 := by
          rcases eq_or_lt_of_le ht_mem.2 with rfl | hlt
          · exfalso
            have h_int := integrable_id_G E hE
            have h_m1 := setIntegral_inter_diff E (measurableSet_thresholdSet 0) hSol.1.1 h_int
            have h_m2 := setIntegral_inter_diff E hSol.1.1 (measurableSet_thresholdSet 0) h_int
            rw [inter_comm Θ₁ (thresholdSet 0)] at h_m2
            have hD0 : ∫ θ in thresholdSet 0 \ Θ₁, (θ - 0) ∂E.G +
                ∫ θ in Θ₁ \ thresholdSet 0, (0 - θ) ∂E.G = 0 := by
              have h1 : ∫ θ in thresholdSet 0 \ Θ₁, (θ - 0) ∂E.G =
                  ∫ θ in thresholdSet 0 \ Θ₁, θ ∂E.G := by simp
              have h2 : ∫ θ in Θ₁ \ thresholdSet 0, (0 - θ) ∂E.G =
                  - ∫ θ in Θ₁ \ thresholdSet 0, θ ∂E.G := by
                simp_rw [zero_sub]; rw [integral_neg]
              linarith
            have h_sd := thresholdSet_symmDiff_null_of_zero_int E hE hSol.1.1 hSol.1.2.1 hD0
            have h_geq := measureReal_eq_of_symmDiff_null E hSol.1.1 (measurableSet_thresholdSet 0) h_sd
            linarith
          · exact hlt
        have hm₁_pos : 0 < ∫ θ in Θ₁, θ ∂E.G := by
          by_contra hle; push_neg at hle
          rw [← setIntegral_u_eq_id E h5.1 hSol.1.1 hSol.1.2.1] at hle
          have : E.J Θ₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle ENNReal.toReal_nonneg
          linarith
        have hm₁_lt_m0 : m t < m 0 := by
          have h_sub : thresholdSet 0 ⊆ thresholdSet t :=
            fun θ ⟨hss, hge⟩ => ⟨hss, ht_lt0.le.trans hge⟩
          have h_int := integrable_id_G E hE
          have h_split : m t = m 0 + ∫ θ in thresholdSet t \ thresholdSet 0, θ ∂E.G := by
            dsimp only [m]
            rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left fun _ h => h)
              ((measurableSet_thresholdSet t).diff (measurableSet_thresholdSet 0))
              h_int.integrableOn h_int.integrableOn, union_sdiff_cancel h_sub]
          have h_np : ∫ θ in thresholdSet t \ thresholdSet 0, θ ∂E.G ≤ 0 :=
            setIntegral_nonpos ((measurableSet_thresholdSet t).diff (measurableSet_thresholdSet 0))
              fun θ hθ => by
                by_contra hpos; push_neg at hpos
                exact hθ.2 ⟨hθ.1.1, hpos.le⟩
          have hm_le : m t ≤ m 0 := by linarith
          rcases eq_or_lt_of_le hm_le with heq | hlt
          · exfalso
            have h_diff0 : ∫ θ in thresholdSet t \ thresholdSet 0, (-θ) ∂E.G = 0 := by
              rw [integral_neg]; linarith
            have hae0 : ∀ᵐ θ ∂(E.G.restrict (thresholdSet t \ thresholdSet 0)), (-θ) = 0 := by
              refine (integral_eq_zero_iff_of_nonneg_ae ?_ h_int.neg.integrableOn).mp h_diff0
              filter_upwards [ae_restrict_mem ((measurableSet_thresholdSet t).diff (measurableSet_thresholdSet 0))]
                with θ hθ
              by_contra hlt_neg; push_neg at hlt_neg
              exact hθ.2 ⟨hθ.1.1, (neg_lt_zero.mp hlt_neg).le⟩
            have h_inter := measure_restrict_ne_zero E measurable_id.neg hae0
            have h_s : thresholdSet t \ thresholdSet 0 ⊆
                (thresholdSet t \ thresholdSet 0) ∩ {θ : ℝ | -θ ≠ 0} := by
              intro θ hθ
              have hθ_lt : θ < 0 := by
                by_contra hge; push_neg at hge
                exact hθ.2 ⟨hθ.1.1, hge⟩
              exact ⟨hθ, neg_ne_zero.mpr (ne_of_lt hθ_lt)⟩
            have h_null_diff : E.G (thresholdSet t \ thresholdSet 0) = 0 := measure_mono_null h_s h_inter
            have hg_eq0 : g t = g 0 := by
              dsimp only [g]
              rw [← union_sdiff_cancel h_sub, measureReal_union (disjoint_sdiff_self_right.mono_left fun _ h => h)
                ((measurableSet_thresholdSet t).diff (measurableSet_thresholdSet 0))]
              simp [measureReal_def, h_null_diff]
            have hm_eq0 : ∫ θ in thresholdSet 0, θ ∂E.G = ∫ θ in Θ₁, θ ∂E.G := by
              change m 0 = ∫ θ in Θ₁, θ ∂E.G
              rw [← heq]; exact hm_eq
            have h_m1 := setIntegral_inter_diff E (measurableSet_thresholdSet 0) hSol.1.1 h_int
            have h_m2 := setIntegral_inter_diff E hSol.1.1 (measurableSet_thresholdSet 0) h_int
            rw [inter_comm Θ₁ (thresholdSet 0)] at h_m2
            have hD0 : ∫ θ in thresholdSet 0 \ Θ₁, (θ - 0) ∂E.G +
                ∫ θ in Θ₁ \ thresholdSet 0, (0 - θ) ∂E.G = 0 := by
              have h1 : ∫ θ in thresholdSet 0 \ Θ₁, (θ - 0) ∂E.G =
                  ∫ θ in thresholdSet 0 \ Θ₁, θ ∂E.G := by simp
              have h2 : ∫ θ in Θ₁ \ thresholdSet 0, (0 - θ) ∂E.G =
                  - ∫ θ in Θ₁ \ thresholdSet 0, θ ∂E.G := by
                simp_rw [zero_sub]; rw [integral_neg]
              linarith
            have h_sd0 := thresholdSet_symmDiff_null_of_zero_int E hE hSol.1.1 hSol.1.2.1 hD0
            have hg1_eq0 := measureReal_eq_of_symmDiff_null E hSol.1.1 (measurableSet_thresholdSet 0) h_sd0
            dsimp only [g] at hg_eq0 hg1_eq0
            linarith
          · exact hlt
        let m₁ := ∫ θ in Θ₁, θ ∂E.G
        let g₁ := E.G.real Θ₁
        let S' : Set ℝ := {s ∈ Icc t 0 | m s ≤ m₁}
        have hS'_ne : S'.Nonempty := ⟨t, ⟨le_rfl, ht_lt0.le⟩, hm_eq.le⟩
        have hS'_bdd : BddAbove S' := ⟨0, fun _ h => h.1.2⟩
        let t' : ℝ := sSup S'
        have ht'_mem : t' ∈ Icc t 0 := ⟨le_csSup hS'_bdd ⟨⟨le_rfl, ht_lt0.le⟩, hm_eq.le⟩,
          csSup_le hS'_ne fun _ h => h.1.2⟩
        have hS'_closed : IsClosed S' := isClosed_Icc.inter (isClosed_le hm_cont continuous_const)
        have ht'_in : t' ∈ S' := hS'_closed.csSup_mem hS'_ne hS'_bdd
        have ht'_lt0 : t' < 0 := by
          rcases eq_or_lt_of_le ht'_mem.2 with heq | hlt
          · exfalso; have := ht'_in.2; rw [heq] at this; change m 0 ≤ m₁ at this
            have : m t = m₁ := hm_eq
            linarith
          · exact hlt
        have hm_gt : ∀ s ∈ Ioc t' 0, m₁ < m s := by
          intro s hs
          by_contra hle; push_neg at hle
          have hs_in : s ∈ S' := ⟨⟨ht'_mem.1.trans hs.1.le, hs.2⟩, hle⟩
          exact absurd (le_csSup hS'_bdd hs_in) (not_le_of_gt hs.1)
        have hm_t' : m t' = m₁ := by
          have h_ge : m₁ ≤ m t' := by
            have h_seq : Filter.Tendsto (fun n : ℕ => t' + (-t') / ((n : ℝ) + 2)) Filter.atTop (𝓝 t') := by
              have h0 : Filter.Tendsto (fun n : ℕ => (-t') / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop
                  (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
              simpa using tendsto_const_nhds.add h0
            have h_pos_seq : ∀ n : ℕ, m₁ ≤ m (t' + (-t') / ((n : ℝ) + 2)) := fun n => by
              refine (hm_gt _ ⟨?_, ?_⟩).le
              · have : 0 < (-t') / ((n : ℝ) + 2) := div_pos (neg_pos.mpr ht'_lt0) (by positivity)
                linarith
              · have h_div : (-t') / ((n : ℝ) + 2) ≤ -t' :=
                  div_le_self (neg_pos.mpr ht'_lt0).le (by linarith)
                linarith
            exact ge_of_tendsto (hm_cont.continuousAt.tendsto.comp h_seq) (Filter.Eventually.of_forall h_pos_seq)
          exact le_antisymm ht'_in.2 h_ge
        have hg_t' : g t' = g t :=
          (integral_Ico_threshold_eq_zero_null E hE ht'_mem.1 ht'_lt0 (by dsimp only [m] at hm_t' ⊢; rw [hm_t', hm_eq])).symm
        have hg₁_pos : 0 < g₁ := by
          by_contra hle; push_neg at hle
          have h0 : g₁ = 0 := le_antisymm hle ENNReal.toReal_nonneg
          have hG0 : E.G Θ₁ = 0 := (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
          rw [Measure.restrict_eq_zero.mpr hG0, integral_zero_measure] at hm₁_pos
          linarith
        have hg_t'_gt : g₁ < g t' := by dsimp only [g₁, g] at *; linarith
        have hg_t'_pos : 0 < g t' := hg₁_pos.trans hg_t'_gt
        have h_ratio_lt : m t' / g t' < m₁ / g₁ := by
          rw [hm_t']
          exact div_lt_div_of_pos_left hm₁_pos hg₁_pos hg_t'_gt
        have h_ratio_tend2 : Filter.Tendsto (fun s => m s / g s) (𝓝 t') (𝓝 (m t' / g t')) :=
          hm_cont.continuousAt.div hg_cont.continuousAt hg_t'_pos.ne'
        have h_ev : ∀ᶠ s in 𝓝 t', m s / g s < m₁ / g₁ ∧ 0 < g s :=
          ((tendsto_order.1 h_ratio_tend2).2 (m₁ / g₁) h_ratio_lt).and
            ((tendsto_order.1 hg_cont.continuousAt.tendsto).1 0 hg_t'_pos)
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp h_ev
        let s : ℝ := t' + min ((-t') / 2) (δ / 2)
        have hs_gt : t' < s := by
          have : 0 < min ((-t') / 2) (δ / 2) := lt_min (by linarith) (by linarith)
          linarith
        have hs_le0 : s ≤ 0 := by
          have : min ((-t') / 2) (δ / 2) ≤ (-t') / 2 := min_le_left _ _
          linarith
        have hs_ball : dist s t' < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have : min ((-t') / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
          linarith
        obtain ⟨hs_ratio, hs_g_pos⟩ := hδ_ball hs_ball
        have hm_s_gt : m₁ < m s := hm_gt s ⟨hs_gt, hs_le0⟩
        have h_acc_sub : accSet E Θ₁ ⊆ accSet E (thresholdSet s) := by
          intro l ⟨hl, hv⟩
          refine ⟨hl, ?_⟩
          rw [setIntegral_v_eq E hE h5 (measurableSet_thresholdSet s) (thresholdSet_sub s) hl]
          rw [setIntegral_v_eq E hE h5 hSol.1.1 hSol.1.2.1 hl] at hv
          have hl_ge : m₁ / g₁ ≤ l := (div_le_iff₀ hg₁_pos).mpr (by dsimp only [m₁, g₁]; linarith)
          have hl_s : m s / g s ≤ l := hs_ratio.le.trans hl_ge
          have := (div_le_iff₀ hs_g_pos).mp hl_s
          dsimp only [m, g] at this
          linarith
        have hF_acc_pos : 0 < E.F.real (accSet E Θ₁) := by
          by_contra hle; push_neg at hle
          have h0 : E.F.real (accSet E Θ₁) = 0 := le_antisymm hle ENNReal.toReal_nonneg
          have hJ0 : E.J Θ₁ = 0 := by
            dsimp only [Env.J]
            change (∫ θ in Θ₁, E.u θ ∂E.G) * E.F.real (accSet E Θ₁) = 0
            rw [h0, mul_zero]
          linarith
        have hF_mono : E.F.real (accSet E Θ₁) ≤ E.F.real (accSet E (thresholdSet s)) :=
          measureReal_mono h_acc_sub
        have hJ_lt : E.J Θ₁ < E.J (thresholdSet s) := by
          dsimp only [Env.J]
          rw [setIntegral_u_eq_id E h5.1 hSol.1.1 hSol.1.2.1,
            setIntegral_u_eq_id E h5.1 (measurableSet_thresholdSet s) (thresholdSet_sub s)]
          change m₁ * E.F.real (accSet E Θ₁) < m s * E.F.real (accSet E (thresholdSet s))
          calc m₁ * E.F.real (accSet E Θ₁)
              < m s * E.F.real (accSet E Θ₁) := mul_lt_mul_of_pos_right hm_s_gt hF_acc_pos
            _ ≤ m s * E.F.real (accSet E (thresholdSet s)) :=
              mul_le_mul_of_nonneg_left hF_mono (hm₁_pos.trans hm_s_gt).le
        exact not_lt_of_ge (hSol.2 _ (thresholdSet_feasible_of_nonpos E hE h5 hs_le0)) hJ_lt
