-- Prove2me | solution 1 for UnanimousConsent.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:36:18.081509+00:00
-- url     : https://prove2.me/submissions/dbf9f989-d52f-4018-8e51-8d9eb3b949d2

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes

open MeasureTheory Set Filter Topology
namespace UnanimousConsent

lemma ae_mem_Θ (E : Env) (hE : E.Standing) : ∀ᵐ θ ∂E.G, θ ∈ stateSpace := by
  rw [ae_iff]; exact hE.G_supp

lemma integrable_of_bdd (E : Env) (hE : E.Standing) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ θ ∈ stateSpace, |f θ| ≤ C) : Integrable f E.G := by
  have := hE.G_prob
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Θ E hE] with θ hθ
  simpa [Real.norm_eq_abs] using hC θ hθ

lemma tail_eq_indicator (E : Env) (hE : E.Standing) (f : ℝ → ℝ) (t : ℝ) :
    ∫ θ in thresholdSet t, f θ ∂E.G = ∫ θ, (Ici t).indicator f θ ∂E.G := by
  rw [integral_indicator measurableSet_Ici]
  apply setIntegral_congr_set
  filter_upwards [ae_mem_Θ E hE] with θ hθ
  exact propext ⟨fun h => h.2, fun h => ⟨hθ, h⟩⟩

lemma cont_tail (E : Env) (hE : E.Standing) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ θ ∈ stateSpace, |f θ| ≤ C) :
    Continuous (fun t => ∫ θ in thresholdSet t, f θ ∂E.G) := by
  have := hE.G_prob
  simp_rw [tail_eq_indicator E hE f]
  rw [continuous_iff_continuousAt]
  intro t0
  apply continuousAt_of_dominated (bound := fun _ => C)
  · exact Eventually.of_forall fun t => (hf.indicator measurableSet_Ici).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    filter_upwards [ae_mem_Θ E hE] with θ hθ
    by_cases h : θ ∈ Ici t
    · simpa [indicator_of_mem h, Real.norm_eq_abs] using hC θ hθ
    · simp only [indicator_of_notMem h, norm_zero]
      exact (abs_nonneg _).trans (hC θ hθ)
  · exact integrable_const C
  · have hs : E.G {t0} = 0 := hE.G_density (Real.volume_singleton)
    have : ∀ᵐ θ ∂E.G, θ ≠ t0 := by
      rw [ae_iff]; simpa using hs
    filter_upwards [this] with θ hθ
    rcases lt_or_gt_of_ne hθ with h | h
    · -- θ < t0 : eventually t > θ, indicator = 0
      apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [Ioi_mem_nhds h] with t ht
      simp [indicator, not_le.mpr (show θ < t from ht)]
    · have e : (fun _ : ℝ => f θ) =ᶠ[𝓝 t0] fun t => (Ici t).indicator f θ := by
        filter_upwards [Iio_mem_nhds h] with t ht
        simp [indicator, (show t ≤ θ from le_of_lt ht)]
      exact continuousAt_const.congr e

lemma bathtub (E : Env) (hE : E.Standing) {Θ' : Set ℝ} (hm : MeasurableSet Θ')
    (hsub : Θ' ⊆ stateSpace) {t : ℝ} (ht : t ∈ stateSpace)
    (hmass : E.G.real (thresholdSet t) = E.G.real Θ') {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ θ ∈ stateSpace, |g θ| ≤ C) (hmono : MonotoneOn g stateSpace) :
    ∫ θ in Θ', g θ ∂E.G ≤ ∫ θ in thresholdSet t, g θ ∂E.G := by
  have := hE.G_prob
  have hi := integrable_of_bdd E hE hg hC
  have hT : MeasurableSet (thresholdSet t) := measurableSet_Icc.inter measurableSet_Ici
  have a1 := integral_inter_add_sdiff (s := thresholdSet t) hm hi.integrableOn
  have a2 := integral_inter_add_sdiff (s := Θ') hT hi.integrableOn
  rw [inter_comm Θ' (thresholdSet t)] at a2
  have h1 : g t * E.G.real (thresholdSet t \ Θ') ≤ ∫ θ in thresholdSet t \ Θ', g θ ∂E.G := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hi.integrableOn (hT.diff hm)
      fun θ hθ => hmono ht hθ.1.1 hθ.1.2
  have h2 : ∫ θ in Θ' \ thresholdSet t, g θ ∂E.G ≤ g t * E.G.real (Θ' \ thresholdSet t) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on hi.integrableOn (integrable_const _) (hm.diff hT) fun θ hθ => ?_
    have : θ < t := by
      by_contra h; exact hθ.2 ⟨hsub hθ.1, not_lt.mp h⟩
    exact hmono (hsub hθ.1) ht this.le
  have e1 := measureReal_inter_add_sdiff (μ := E.G) (s := thresholdSet t) hm
  have e2 := measureReal_inter_add_sdiff (μ := E.G) (s := Θ') hT
  rw [inter_comm Θ' (thresholdSet t)] at e2
  have : E.G.real (thresholdSet t \ Θ') = E.G.real (Θ' \ thresholdSet t) := by linarith
  rw [this] at h1
  linarith

lemma ivt_threshold (E : Env) (hE : E.Standing) (Θ' : Set ℝ) (hsub : Θ' ⊆ stateSpace) :
    ∃ t ∈ stateSpace, E.G.real (thresholdSet t) = E.G.real Θ' := by
  have := hE.G_prob
  have hc : Continuous (fun t => E.G.real (thresholdSet t)) := by
    have := cont_tail E hE (f := fun _ => (1:ℝ)) measurable_const (C := 1)
      (fun _ _ => by simp)
    simpa [setIntegral_const] using this
  have hΘ1 : E.G stateSpace = 1 := (prob_compl_eq_zero_iff measurableSet_Icc).mp hE.G_supp
  have hm1 : E.G.real (thresholdSet (-1)) = 1 := by
    have : thresholdSet (-1) = stateSpace := by
      ext x; simp only [thresholdSet, stateSpace, mem_inter_iff, mem_Icc, mem_Ici]; tauto
    rw [this, measureReal_def, hΘ1]; simp
  have hm2 : E.G.real (thresholdSet 1) = 0 := by
    have : thresholdSet 1 = {1} := by
      ext x; simp only [thresholdSet, stateSpace, mem_inter_iff, mem_Icc, mem_Ici,
        mem_singleton_iff]; constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; linarith
      · rintro rfl; norm_num
    rw [this, measureReal_def, hE.G_density (Real.volume_singleton)]; simp
  have hmem : E.G.real Θ' ∈ Icc (E.G.real (thresholdSet 1)) (E.G.real (thresholdSet (-1))) := by
    rw [hm1, hm2]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn hmem
  exact ⟨t, ht, hteq⟩

/-- `J` is bounded above under the standing assumptions. -/
lemma J_le_bound_aux (E : Env) (hE : E.Standing) :
    ∃ C : ℝ, ∀ Θ₁, Θ₁ ⊆ stateSpace → E.J Θ₁ ≤ C := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨C, hC⟩ := hE.u_bdd
  refine ⟨C, fun Θ₁ hΘ₁ => ?_⟩
  have hn : ‖∫ θ in Θ₁, E.u θ ∂E.G‖ ≤ C * E.G.real Θ₁ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun θ hθ => by simpa [Real.norm_eq_abs] using hC θ (hΘ₁ hθ))
  have hC0 : 0 ≤ C := by
    obtain ⟨θ, hθ, _⟩ := hE.u_neg
    exact (abs_nonneg _).trans (hC θ hθ)
  have hG1 : E.G.real Θ₁ ≤ 1 := measureReal_le_one
  have hF0 : 0 ≤ E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := measureReal_nonneg
  have hF1 : E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} ≤ 1 := measureReal_le_one
  unfold Env.J
  have h1 : (∫ θ in Θ₁, E.u θ ∂E.G) ≤ C := by
    have := (Real.norm_eq_abs _ ▸ hn)
    have := le_abs_self (∫ θ in Θ₁, E.u θ ∂E.G)
    nlinarith
  rcases le_total 0 (∫ θ in Θ₁, E.u θ ∂E.G) with h | h
  · nlinarith
  · nlinarith

lemma acc_meas_aux (E : Env) (hE : E.Standing) (Θ₁ : Set ℝ) :
    MeasurableSet {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := by
  have := hE.G_prob
  have hm : Measurable (fun l => ∫ θ in Θ₁, E.v θ l ∂E.G) :=
    (StronglyMeasurable.integral_prod_left (μ := E.G.restrict Θ₁)
      hE.v_meas.stronglyMeasurable).measurable
  exact hE.Λ_meas.inter (measurableSet_le measurable_const hm)

lemma thr_meas (t : ℝ) : MeasurableSet (thresholdSet t) := measurableSet_Icc.inter measurableSet_Ici
lemma thr_sub (t : ℝ) : thresholdSet t ⊆ stateSpace := inter_subset_left

lemma v_meas_l (E : Env) (hE : E.Standing) (l : ℝ) : Measurable (fun θ => E.v θ l) :=
  hE.v_meas.comp (measurable_id.prodMk measurable_const)

lemma compl_int (E : Env) (hE : E.Standing) {S : Set ℝ} (hm : MeasurableSet S)
    (hsub : S ⊆ stateSpace) :
    ∫ θ in stateSpace \ S, E.u θ ∂E.G = ∫ θ in stateSpace, E.u θ ∂E.G - ∫ θ in S, E.u θ ∂E.G := by
  obtain ⟨C, hC⟩ := hE.u_bdd
  exact setIntegral_sdiff hm (integrable_of_bdd E hE hE.u_meas hC).integrableOn hsub

lemma reduce_thr (E : Env) (hE : E.Standing) (hu : E.UIsState) (hpos : E.PositivelyAligned)
    (Θ' : Set ℝ) (hΘ' : E.PStarFeasible Θ') :
    E.J Θ' ≤ 0 ∨ ∃ t ∈ Icc (0:ℝ) 1, ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G ≤ 0 ∧
      E.J Θ' ≤ E.J (thresholdSet t) := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨hm, hsub, hic⟩ := hΘ'
  obtain ⟨Cu, hCu⟩ := hE.u_bdd
  obtain ⟨Cv, hCv⟩ := hE.v_bdd
  have humono : MonotoneOn E.u stateSpace := by
    intro x hx y hy hxy; rw [hu x hx, hu y hy]; exact hxy
  by_cases hU : ∫ θ in Θ', E.u θ ∂E.G ≤ 0
  · left; unfold Env.J; exact mul_nonpos_of_nonpos_of_nonneg hU measureReal_nonneg
  right
  push Not at hU
  have hne : Θ' ≠ ∅ := by rintro rfl; simp at hU
  have hic' := hic hne
  obtain ⟨t, htΘ, hmass⟩ := ivt_threshold E hE Θ' hsub
  have hA : ∫ θ in Θ', E.u θ ∂E.G ≤ ∫ θ in thresholdSet t, E.u θ ∂E.G :=
    bathtub E hE hm hsub htΘ hmass hE.u_meas hCu humono
  have hacc : {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ', E.v θ l ∂E.G} ⊆
      {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in thresholdSet t, E.v θ l ∂E.G} := by
    rintro l ⟨hl, h0⟩
    exact ⟨hl, h0.trans (bathtub E hE hm hsub htΘ hmass (v_meas_l E hE l)
      (fun θ hθ => hCv θ hθ l hl) (hpos l hl))⟩
  have hICt : ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G ≤ 0 := by
    rw [compl_int E hE (thr_meas t) (thr_sub t)]
    rw [compl_int E hE hm hsub] at hic'
    linarith
  have hJt : E.J Θ' ≤ E.J (thresholdSet t) := by
    unfold Env.J
    calc (∫ θ in Θ', E.u θ ∂E.G) * E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ', E.v θ l ∂E.G}
        ≤ (∫ θ in thresholdSet t, E.u θ ∂E.G) *
            E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ', E.v θ l ∂E.G} :=
          mul_le_mul_of_nonneg_right hA measureReal_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hacc) (by linarith)
  rcases le_or_gt 0 t with ht0 | ht0
  · exact ⟨t, ⟨ht0, htΘ.2⟩, hICt, hJt⟩
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, hJt.trans ?_⟩
    · apply setIntegral_nonpos (measurableSet_Icc.diff (thr_meas 0))
      intro θ hθ
      rw [hu θ hθ.1]
      by_contra h
      exact hθ.2 ⟨hθ.1, le_of_lt (not_le.mp h)⟩
    · have hsub0 : thresholdSet 0 ⊆ thresholdSet t := fun θ hθ => ⟨hθ.1, ht0.le.trans hθ.2⟩
      have hneg : ∀ θ ∈ thresholdSet t \ thresholdSet 0, θ < 0 := by
        intro θ hθ
        by_contra h
        exact hθ.2 ⟨hθ.1.1, not_lt.mp h⟩
      have hsplit : ∀ f : ℝ → ℝ, Integrable f E.G → ∫ θ in thresholdSet t, f θ ∂E.G =
          ∫ θ in thresholdSet 0, f θ ∂E.G + ∫ θ in thresholdSet t \ thresholdSet 0, f θ ∂E.G := by
        intro f hf
        rw [setIntegral_sdiff (thr_meas 0) hf.integrableOn hsub0]; ring
      have hiu := integrable_of_bdd E hE hE.u_meas hCu
      have hA0 : ∫ θ in thresholdSet t, E.u θ ∂E.G ≤ ∫ θ in thresholdSet 0, E.u θ ∂E.G := by
        rw [hsplit _ hiu]
        have : ∫ θ in thresholdSet t \ thresholdSet 0, E.u θ ∂E.G ≤ 0 := by
          apply setIntegral_nonpos ((thr_meas t).diff (thr_meas 0))
          intro θ hθ; rw [hu θ hθ.1.1]; exact (hneg θ hθ).le
        linarith
      have hacc0 : {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in thresholdSet t, E.v θ l ∂E.G} ⊆
          {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in thresholdSet 0, E.v θ l ∂E.G} := by
        rintro l ⟨hl, h0⟩
        refine ⟨hl, ?_⟩
        have hiv := integrable_of_bdd E hE (v_meas_l E hE l) (fun θ hθ => hCv θ hθ l hl)
        have h0Θ : (0:ℝ) ∈ stateSpace := ⟨by norm_num, by norm_num⟩
        rcases le_or_gt 0 (E.v 0 l) with hc | hc
        · have : (E.G.real (thresholdSet 0)) • E.v 0 l ≤ ∫ θ in thresholdSet 0, E.v θ l ∂E.G := by
            rw [← setIntegral_const]
            exact setIntegral_mono_on (integrable_const _) hiv.integrableOn (thr_meas 0)
              fun θ hθ => hpos l hl h0Θ hθ.1 hθ.2
          exact (smul_nonneg measureReal_nonneg hc).trans this
        · rw [hsplit _ hiv] at h0
          have : ∫ θ in thresholdSet t \ thresholdSet 0, E.v θ l ∂E.G ≤ 0 := by
            apply setIntegral_nonpos ((thr_meas t).diff (thr_meas 0))
            intro θ hθ
            exact (hpos l hl hθ.1.1 h0Θ (hneg θ hθ).le).trans hc.le
          linarith
      unfold Env.J
      exact mul_le_mul hA0 (measureReal_mono hacc0) measureReal_nonneg (by linarith)



/-! ### Section 5 specifics -/

lemma id_integrable (E : Env) (hE : E.Standing) : Integrable (fun θ : ℝ => θ) E.G :=
  integrable_of_bdd E hE measurable_id (C := 1) (fun θ hθ => abs_le.mpr ⟨hθ.1, hθ.2⟩)

lemma int_u_sec5 (E : Env) (h5 : E.IsSec5) {S : Set ℝ} (hm : MeasurableSet S)
    (hsub : S ⊆ stateSpace) : ∫ θ in S, E.u θ ∂E.G = ∫ θ in S, θ ∂E.G :=
  setIntegral_congr_fun hm fun θ hθ => h5.1 θ (hsub hθ)

lemma int_v_sec5 (E : Env) (hE : E.Standing) (h5 : E.IsSec5) {S : Set ℝ} (hm : MeasurableSet S)
    (hsub : S ⊆ stateSpace) {l : ℝ} (hl : l ∈ E.Λ) :
    ∫ θ in S, E.v θ l ∂E.G = l * E.G.real S - ∫ θ in S, θ ∂E.G := by
  have := hE.G_prob
  rw [setIntegral_congr_fun hm fun θ hθ => h5.2.1 θ (hsub hθ) l hl]
  rw [integral_sub (integrable_const l) (id_integrable E hE).integrableOn, setIntegral_const,
    smul_eq_mul, mul_comm]

lemma priorMean_eq (E : Env) (hE : E.Standing) : priorMean E.G = ∫ θ in stateSpace, θ ∂E.G := by
  unfold priorMean
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_Θ E hE)]

lemma int_Θ_u (E : Env) (hE : E.Standing) (h5 : E.IsSec5) :
    ∫ θ in stateSpace, E.u θ ∂E.G = priorMean E.G := by
  rw [int_u_sec5 E h5 (show MeasurableSet stateSpace from measurableSet_Icc) subset_rfl,
    priorMean_eq E hE]

/-- equality case of the bathtub inequality for `g = id`. -/
lemma bathtub_eq (E : Env) (hE : E.Standing) {Θ' : Set ℝ} (hm : MeasurableSet Θ')
    (hsub : Θ' ⊆ stateSpace) {t : ℝ} (ht : t ∈ stateSpace)
    (hmass : E.G.real (thresholdSet t) = E.G.real Θ')
    (hint : ∫ θ in thresholdSet t, θ ∂E.G ≤ ∫ θ in Θ', θ ∂E.G) :
    E.G (symmDiff Θ' (thresholdSet t)) = 0 := by
  have := hE.G_prob
  have hi := id_integrable E hE
  have hT : MeasurableSet (thresholdSet t) := thr_meas t
  have a1 := integral_inter_add_sdiff (s := thresholdSet t) hm hi.integrableOn
  have a2 := integral_inter_add_sdiff (s := Θ') hT hi.integrableOn
  rw [inter_comm Θ' (thresholdSet t)] at a2
  have e1 := measureReal_inter_add_sdiff (μ := E.G) (s := thresholdSet t) hm
  have e2 := measureReal_inter_add_sdiff (μ := E.G) (s := Θ') hT
  rw [inter_comm Θ' (thresholdSet t)] at e2
  have hmeq : E.G.real (thresholdSet t \ Θ') = E.G.real (Θ' \ thresholdSet t) := by linarith
  -- integrals of θ - t
  have i1 : 0 ≤ ∫ θ in thresholdSet t \ Θ', (θ - t) ∂E.G :=
    setIntegral_nonneg (hT.diff hm) fun θ hθ => sub_nonneg.mpr hθ.1.2
  have hlt : ∀ θ ∈ Θ' \ thresholdSet t, θ < t := by
    intro θ hθ; by_contra h; exact hθ.2 ⟨hsub hθ.1, not_lt.mp h⟩
  have i2eq : ∫ θ in Θ' \ thresholdSet t, (t - θ) ∂E.G =
      t * E.G.real (Θ' \ thresholdSet t) - ∫ θ in Θ' \ thresholdSet t, θ ∂E.G := by
    rw [integral_sub (integrable_const t) hi.integrableOn, setIntegral_const, smul_eq_mul, mul_comm]
  have i1eq : ∫ θ in thresholdSet t \ Θ', (θ - t) ∂E.G =
      ∫ θ in thresholdSet t \ Θ', θ ∂E.G - t * E.G.real (thresholdSet t \ Θ') := by
    rw [integral_sub hi.integrableOn (integrable_const t), setIntegral_const, smul_eq_mul, mul_comm]
  have i2 : 0 ≤ ∫ θ in Θ' \ thresholdSet t, (t - θ) ∂E.G :=
    setIntegral_nonneg (hm.diff hT) fun θ hθ => (sub_pos.mpr (hlt θ hθ)).le
  have hzero : ∫ θ in Θ' \ thresholdSet t, (t - θ) ∂E.G = 0 := by
    rw [hmeq] at i1eq; linarith
  have hnull : E.G (Θ' \ thresholdSet t) = 0 := by
    by_contra hne
    have hpos' : 0 < ∫ θ in Θ' \ thresholdSet t, (t - θ) ∂E.G := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have : Function.support (fun θ : ℝ => t - θ) ∩ (Θ' \ thresholdSet t) =
            Θ' \ thresholdSet t := by
          apply inter_eq_right.mpr
          intro θ hθ; exact (sub_pos.mpr (hlt θ hθ)).ne'
        rw [this]; exact pos_iff_ne_zero.mpr hne
      · filter_upwards [ae_restrict_mem (hm.diff hT)] with θ hθ using (sub_pos.mpr (hlt θ hθ)).le
      · exact ((integrable_const t).sub hi).integrableOn
    linarith
  have hnull2 : E.G (thresholdSet t \ Θ') = 0 := by
    have : E.G.real (thresholdSet t \ Θ') = 0 := by
      rw [hmeq, measureReal_def, hnull]; rfl
    rwa [measureReal_eq_zero_iff] at this
  rw [symmDiff_def]
  exact measure_union_null hnull hnull2

lemma tail_u_nonneg (E : Env) (hu : E.UIsState) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ θ in thresholdSet t, E.u θ ∂E.G := by
  apply setIntegral_nonneg (thr_meas t)
  intro θ hθ; rw [hu θ hθ.1]; exact ht.trans hθ.2

lemma max_thr_gen (E : Env) (hE : E.Standing) (hu : E.UIsState) :
    ∃ ts ∈ {t ∈ Icc (-1:ℝ) 1 | ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G ≤ 0 ∧
      0 ≤ ∫ θ in thresholdSet t, E.u θ ∂E.G},
      ∀ t ∈ {t ∈ Icc (-1:ℝ) 1 | ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G ≤ 0 ∧
      0 ≤ ∫ θ in thresholdSet t, E.u θ ∂E.G},
        E.J (thresholdSet t) ≤ E.J (thresholdSet ts) := by
  have := hE.G_prob
  have := hE.F_prob
  set K := {t ∈ Icc (-1:ℝ) 1 | ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G ≤ 0 ∧
      0 ≤ ∫ θ in thresholdSet t, E.u θ ∂E.G} with hK
  obtain ⟨Cu, hCu⟩ := hE.u_bdd
  obtain ⟨Cv, hCv⟩ := hE.v_bdd
  set a : ℝ → ℝ := fun t => ∫ θ in thresholdSet t, E.u θ ∂E.G with ha
  have ha_cont : Continuous a := cont_tail E hE hE.u_meas hCu
  have hK0 : (0:ℝ) ∈ K := by
    refine ⟨⟨by norm_num, zero_le_one⟩, ?_, tail_u_nonneg E hu le_rfl⟩
    apply setIntegral_nonpos (measurableSet_Icc.diff (thr_meas 0))
    intro θ hθ
    rw [hu θ hθ.1]
    by_contra h
    exact hθ.2 ⟨hθ.1, le_of_lt (not_le.mp h)⟩
  have hKc : IsCompact K := by
    apply isCompact_Icc.inter_right
    have : (fun t => ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G) =
        fun t => ∫ θ in stateSpace, E.u θ ∂E.G - a t := by
      funext t; exact compl_int E hE (thr_meas t) (thr_sub t)
    have hc : Continuous (fun t => ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G) := by
      rw [this]; exact continuous_const.sub ha_cont
    exact (isClosed_le hc continuous_const).inter (isClosed_le continuous_const ha_cont)
  set S := (fun t => E.J (thresholdSet t)) '' K with hS
  obtain ⟨C, hC⟩ := J_le_bound_aux E hE
  have hSb : BddAbove S := ⟨C, by rintro _ ⟨t, _, rfl⟩; exact hC _ (thr_sub t)⟩
  have hSn : S.Nonempty := ⟨_, 0, hK0, rfl⟩
  obtain ⟨w, -, hw, hwS⟩ := exists_seq_tendsto_sSup hSn hSb
  choose x hxK hxw using hwS
  obtain ⟨ts, htsK, φ, hφ, hlim⟩ := hKc.tendsto_subseq hxK
  refine ⟨ts, htsK, fun t ht => ?_⟩
  have hle : E.J (thresholdSet t) ≤ sSup S := le_csSup hSb ⟨t, ht, rfl⟩
  refine hle.trans ?_
  -- the main usc argument
  set τ := x ∘ φ with hτ
  have hJτ : Tendsto (fun n => E.J (thresholdSet (τ n))) atTop (𝓝 (sSup S)) := by
    have : (fun n => E.J (thresholdSet (τ n))) = w ∘ φ := by
      funext n; simp [hτ, hxw]
    rw [this]; exact hw.comp hφ.tendsto_atTop
  have haτ : Tendsto (fun n => a (τ n)) atTop (𝓝 (a ts)) :=
    (ha_cont.tendsto ts).comp hlim
  set acc : ℝ → Set ℝ := fun t => {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in thresholdSet t, E.v θ l ∂E.G}
    with hacc
  have hJeq : ∀ t, E.J (thresholdSet t) = a t * E.F.real (acc t) := fun t => rfl
  have hτ0 : ∀ n, 0 ≤ a (τ n) := fun n => (hxK (φ n)).2.2
  set B : ℕ → Set ℝ := fun N => ⋃ n ≥ N, acc (τ n) with hB
  have hBm : ∀ N, MeasurableSet (B N) := fun N =>
    MeasurableSet.biUnion (Set.to_countable _) fun n _ => acc_meas_aux E hE _
  have hBanti : Antitone B := by
    intro N M hNM l hl
    simp only [hB, mem_iUnion] at hl ⊢
    obtain ⟨n, hn, hl⟩ := hl
    exact ⟨n, hNM.trans hn, hl⟩
  have step1 : ∀ N, sSup S ≤ a ts * E.F.real (B N) := by
    intro N
    have hlim2 : Tendsto (fun n => a (τ n) * E.F.real (B N)) atTop (𝓝 (a ts * E.F.real (B N))) :=
      haτ.mul_const _
    refine le_of_tendsto_of_tendsto hJτ hlim2 ?_
    rw [EventuallyLE, eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    rw [hJeq]
    apply mul_le_mul_of_nonneg_left _ (hτ0 n)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro l hl
    simp only [hB, mem_iUnion]
    exact ⟨n, hn, hl⟩
  have hBlim : Tendsto (fun N => E.F.real (B N)) atTop (𝓝 (E.F.real (⋂ N, B N))) := by
    have h := tendsto_measure_iInter_atTop (μ := E.F) (fun N => (hBm N).nullMeasurableSet)
      hBanti ⟨0, measure_ne_top _ _⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have step2 : sSup S ≤ a ts * E.F.real (⋂ N, B N) :=
    ge_of_tendsto ((hBlim.const_mul (a ts))) (Eventually.of_forall step1)
  have hsub : (⋂ N, B N) ⊆ acc ts := by
    intro l hl
    simp only [mem_iInter, hB, mem_iUnion] at hl
    obtain ⟨n0, -, hl0⟩ := hl 0
    have hlΛ : l ∈ E.Λ := hl0.1
    refine ⟨hlΛ, ?_⟩
    have hgc : Continuous (fun t => ∫ θ in thresholdSet t, E.v θ l ∂E.G) :=
      cont_tail E hE (v_meas_l E hE l) (fun θ hθ => hCv θ hθ l hlΛ)
    apply isClosed_Ici.mem_of_frequently_of_tendsto _ ((hgc.tendsto ts).comp hlim)
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hln⟩ := hl N
    exact ⟨n, hn, hln.2⟩
  calc sSup S ≤ a ts * E.F.real (⋂ N, B N) := step2
    _ ≤ a ts * E.F.real (acc ts) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) htsK.2.2
    _ = E.J (thresholdSet ts) := rfl


lemma thr_neg1 : thresholdSet (-1) = stateSpace := by
  ext x; simp only [thresholdSet, stateSpace, mem_inter_iff, mem_Icc, mem_Ici]; tauto

lemma G_Θ_real (E : Env) (hE : E.Standing) : E.G.real stateSpace = 1 := by
  have := hE.G_prob
  have : E.G stateSpace = 1 := (prob_compl_eq_zero_iff measurableSet_Icc).mp hE.G_supp
  rw [measureReal_def, this]; simp

lemma cont_h (E : Env) (hE : E.Standing) (μ : ℝ) :
    Continuous (fun t => ∫ θ in thresholdSet t, θ ∂E.G - μ * E.G.real (thresholdSet t)) := by
  have := hE.G_prob
  have h1 := cont_tail E hE (f := fun θ => θ) measurable_id (C := 1)
    (fun θ hθ => abs_le.mpr ⟨hθ.1, hθ.2⟩)
  have h2 : Continuous (fun t => E.G.real (thresholdSet t)) := by
    have := cont_tail E hE (f := fun _ => (1:ℝ)) measurable_const (C := 1) (fun _ _ => by simp)
    simpa [setIntegral_const] using this
  exact h1.sub (continuous_const.mul h2)

lemma acc_sec5 (E : Env) (hE : E.Standing) (h5 : E.IsSec5) {S : Set ℝ} (hm : MeasurableSet S)
    (hsub : S ⊆ stateSpace) (hp : 0 < E.G.real S) :
    {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in S, E.v θ l ∂E.G} =
      {l | l ∈ E.Λ ∧ (∫ θ in S, θ ∂E.G) / E.G.real S ≤ l} := by
  ext l
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨hl, h⟩
    rw [int_v_sec5 E hE h5 hm hsub hl] at h
    exact ⟨hl, by rw [div_le_iff₀ hp]; linarith⟩
  · rintro ⟨hl, h⟩
    rw [int_v_sec5 E hE h5 hm hsub hl]
    rw [div_le_iff₀ hp] at h
    exact ⟨hl, by linarith⟩

lemma dom_sec5 (E : Env) (hE : E.Standing) (h5 : E.IsSec5) (Θ' : Set ℝ)
    (hΘ' : E.PStarFeasible Θ') (hJ : 0 < E.J Θ') :
    ∃ t0 ∈ {t ∈ Icc (-1:ℝ) 1 | ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G ≤ 0 ∧
      0 ≤ ∫ θ in thresholdSet t, E.u θ ∂E.G},
      E.J Θ' ≤ E.J (thresholdSet t0) ∧
        (E.J (thresholdSet t0) ≤ E.J Θ' → E.G (symmDiff Θ' (thresholdSet t0)) = 0) := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨hm, hsub, hic⟩ := hΘ'
  set p := E.G.real Θ' with hp_def
  set M := ∫ θ in Θ', θ ∂E.G with hM_def
  set m := priorMean E.G with hm_def
  have hJeq : E.J Θ' = M * E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ', E.v θ l ∂E.G} := by
    unfold Env.J; rw [int_u_sec5 E h5 hm hsub]
  have hMpos : 0 < M := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h
      (measureReal_nonneg (μ := E.F) (s := {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ', E.v θ l ∂E.G}))
    linarith
  have hppos : 0 < p := by
    rcases (measureReal_nonneg (μ := E.G) (s := Θ')).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : E.G Θ' = 0 := by
        rw [eq_comm, measureReal_eq_zero_iff] at h; exact h
      have : M = 0 := setIntegral_measure_zero _ h0
      linarith
  have hp1 : p ≤ 1 := measureReal_le_one
  have hne : Θ' ≠ ∅ := by rintro rfl; simp [hM_def] at hMpos
  have hic' := hic hne
  rw [compl_int E hE hm hsub, int_Θ_u E hE h5, int_u_sec5 E h5 hm hsub] at hic'
  -- hic' : m - M ≤ 0
  set μ := M / p with hμ_def
  have hμM : M ≤ μ := by
    rw [hμ_def, le_div_iff₀ hppos]; nlinarith
  have hμp : μ * p = M := by rw [hμ_def]; field_simp
  obtain ⟨t1, ht1Θ, hmass⟩ := ivt_threshold E hE Θ' hsub
  have hA : M ≤ ∫ θ in thresholdSet t1, θ ∂E.G :=
    bathtub E hE hm hsub ht1Θ hmass measurable_id (C := 1)
      (fun θ hθ => abs_le.mpr ⟨hθ.1, hθ.2⟩) (fun x _ y _ h => h)
  set h : ℝ → ℝ := fun t => ∫ θ in thresholdSet t, θ ∂E.G - μ * E.G.real (thresholdSet t)
    with hh
  have hhc := cont_h E hE μ
  have hm1 : h (-1) ≤ 0 := by
    simp only [hh, thr_neg1, G_Θ_real E hE]
    rw [← priorMean_eq E hE]; linarith
  have ht1 : 0 ≤ h t1 := by
    simp only [hh]; rw [hmass]; linarith
  obtain ⟨t0, ht0I, ht0⟩ := intermediate_value_Icc ht1Θ.1 hhc.continuousOn ⟨hm1, ht1⟩
  have hsubT : thresholdSet t1 ⊆ thresholdSet t0 := fun θ hθ => ⟨hθ.1, ht0I.2.trans hθ.2⟩
  set p0 := E.G.real (thresholdSet t0) with hp0_def
  have hp0 : p ≤ p0 := by
    have e : p = E.G.real (thresholdSet t1) := by rw [hmass]
    rw [e]; exact measureReal_mono hsubT
  have ha0 : ∫ θ in thresholdSet t0, θ ∂E.G = μ * p0 := by
    have : h t0 = 0 := ht0
    simp only [hh] at this; linarith
  have hacc_eq : {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in thresholdSet t0, E.v θ l ∂E.G} =
      {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ', E.v θ l ∂E.G} := by
    rw [acc_sec5 E hE h5 (thr_meas t0) (thr_sub t0) (by linarith),
      acc_sec5 E hE h5 hm hsub hppos, ha0]
    congr 2; ext l; simp only [← hp0_def]
    have hp0ne : p0 ≠ 0 := by linarith
    rw [show μ * p0 / p0 = μ by field_simp]
  set Fa := E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ', E.v θ l ∂E.G} with hFa
  have hFapos : 0 < Fa := by
    rw [hJeq] at hJ
    exact pos_of_mul_pos_right hJ hMpos.le
  have hJT : E.J (thresholdSet t0) = μ * p0 * Fa := by
    unfold Env.J
    rw [int_u_sec5 E h5 (thr_meas t0) (thr_sub t0), ha0, hacc_eq]
  have hμpos : 0 < μ := lt_of_lt_of_le hMpos hμM
  refine ⟨t0, ⟨⟨ht0I.1, ht0I.2.trans ht1Θ.2⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [compl_int E hE (thr_meas t0) (thr_sub t0), int_Θ_u E hE h5,
      int_u_sec5 E h5 (thr_meas t0) (thr_sub t0), ha0]
    nlinarith
  · rw [int_u_sec5 E h5 (thr_meas t0) (thr_sub t0), ha0]; positivity
  · rw [hJT, hJeq, ← hμp]
    have := mul_le_mul_of_nonneg_left hp0 hμpos.le
    nlinarith
  · intro hle
    rw [hJT, hJeq, ← hμp] at hle
    have hpp : p0 ≤ p := by
      by_contra hc
      push Not at hc
      have : μ * p * Fa < μ * p0 * Fa := by
        apply mul_lt_mul_of_pos_right _ hFapos
        exact mul_lt_mul_of_pos_left hc hμpos
      linarith
    apply bathtub_eq E hE hm hsub ⟨ht0I.1, ht0I.2.trans ht1Θ.2⟩ (by linarith)
    rw [ha0]; nlinarith


lemma F_Λ_inter (E : Env) (hE : E.Standing) (S : Set ℝ) (hS : MeasurableSet S) :
    E.F (E.Λ ∩ S) = E.F S := by
  have h := hE.F_supp
  apply le_antisymm (measure_mono inter_subset_right)
  calc E.F S ≤ E.F (E.Λ ∩ S) + E.F E.Λᶜ := by
        calc E.F S ≤ E.F ((E.Λ ∩ S) ∪ E.Λᶜ) := measure_mono (by
              intro x hx; by_cases h : x ∈ E.Λ
              · exact Or.inl ⟨h, hx⟩
              · exact Or.inr h)
          _ ≤ _ := measure_union_le _ _
    _ = E.F (E.Λ ∩ S) := by rw [h, add_zero]

lemma pos_sec5 (E : Env) (hE : E.Standing) (h5 : E.IsSec5) (hF : 0 < E.F (Ici (priorMean E.G)))
    (hpos : 0 < E.G (stateSpace ∩ Ioi 0)) : ∃ Θ', E.PStarFeasible Θ' ∧ 0 < E.J Θ' := by
  have := hE.G_prob
  have := hE.F_prob
  set m := priorMean E.G with hm_def
  rcases lt_or_ge 0 m with hm0 | hm0
  · refine ⟨stateSpace, ⟨measurableSet_Icc, subset_rfl, fun _ => by simp⟩, ?_⟩
    unfold Env.J
    have hΘm : MeasurableSet stateSpace := measurableSet_Icc
    rw [int_Θ_u E hE h5, acc_sec5 E hE h5 hΘm subset_rfl (by rw [G_Θ_real E hE]; norm_num),
      G_Θ_real E hE, ← priorMean_eq E hE, div_one]
    apply mul_pos hm0
    rw [measureReal_def]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    have : {l | l ∈ E.Λ ∧ priorMean E.G ≤ l} = E.Λ ∩ Ici (priorMean E.G) := rfl
    rw [this, F_Λ_inter E hE _ measurableSet_Ici]; exact hF.ne'
  · -- m ≤ 0: build a threshold with a small positive mean δ
    set p0 := E.G.real (thresholdSet 0) with hp0
    set M0 := ∫ θ in thresholdSet 0, θ ∂E.G with hM0
    have hsub0 : stateSpace ∩ Ioi 0 ⊆ thresholdSet 0 := fun θ hθ =>
      ⟨hθ.1, mem_Ici.mpr (le_of_lt (mem_Ioi.mp hθ.2))⟩
    have hp0pos : 0 < p0 := by
      rw [hp0, measureReal_def]
      exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono hsub0)).ne' (measure_ne_top _ _)
    have hM0pos : 0 < M0 := by
      rw [hM0, setIntegral_pos_iff_support_of_nonneg_ae]
      · apply lt_of_lt_of_le hpos (measure_mono _)
        intro θ hθ; exact ⟨hθ.2.ne', hsub0 hθ⟩
      · filter_upwards [ae_restrict_mem (thr_meas 0)] with θ hθ using hθ.2
      · exact (id_integrable E hE).integrableOn
    set μ0 := M0 / p0 with hμ0
    have hμ0pos : 0 < μ0 := div_pos hM0pos hp0pos
    -- choose δ
    have hΛ : E.Λ ⊆ ⋃ n : ℕ, Ici (1 / ((n:ℝ) + 1)) := by
      intro l hl
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h5.2.2 l hl)
      exact mem_iUnion.mpr ⟨n, le_of_lt hn⟩
    have htend : Tendsto (fun n : ℕ => E.F (Ici (1 / ((n:ℝ) + 1)))) atTop
        (𝓝 (E.F (⋃ n : ℕ, Ici (1 / ((n:ℝ) + 1))))) := by
      apply tendsto_measure_iUnion_atTop
      intro i j hij x hx
      simp only [mem_Ici] at hx ⊢
      refine le_trans ?_ hx
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hij 1
    have hU1 : E.F (⋃ n : ℕ, Ici (1 / ((n:ℝ) + 1))) = 1 := by
      apply le_antisymm prob_le_one
      have : E.F E.Λ = 1 := by
        have h := F_Λ_inter E hE univ MeasurableSet.univ
        rw [inter_univ, measure_univ] at h; exact h
      calc (1 : ENNReal) = E.F E.Λ := this.symm
        _ ≤ _ := measure_mono hΛ
    rw [hU1] at htend
    have hev1 : ∀ᶠ n : ℕ in atTop, 0 < E.F (Ici (1 / ((n:ℝ) + 1))) :=
      htend.eventually (lt_mem_nhds (by norm_num))
    have hev2 : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ) + 1) < μ0 := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hμ0pos
      rw [eventually_atTop]
      refine ⟨N, fun n hn => lt_of_le_of_lt ?_ hN⟩
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hn 1
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    set δ := 1 / ((n:ℝ) + 1) with hδ
    have hδpos : 0 < δ := by positivity
    set h : ℝ → ℝ := fun t => ∫ θ in thresholdSet t, θ ∂E.G - δ * E.G.real (thresholdSet t)
      with hh
    have hm1 : h (-1) ≤ 0 := by
      simp only [hh, thr_neg1, G_Θ_real E hE]
      rw [← priorMean_eq E hE]; linarith
    have h0 : 0 ≤ h 0 := by
      simp only [hh]
      have : δ * p0 ≤ M0 := by
        rw [hμ0, lt_div_iff₀ hp0pos] at hn2; linarith
      linarith
    obtain ⟨t, htI, ht⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 0)
      (cont_h E hE δ).continuousOn ⟨hm1, h0⟩
    have hsubT : thresholdSet 0 ⊆ thresholdSet t := fun θ hθ => ⟨hθ.1, htI.2.trans hθ.2⟩
    set pt := E.G.real (thresholdSet t) with hpt
    have hpt0 : p0 ≤ pt := measureReal_mono hsubT
    have hat : ∫ θ in thresholdSet t, θ ∂E.G = δ * pt := by
      have : h t = 0 := ht
      simp only [hh] at this; linarith
    refine ⟨thresholdSet t, ⟨thr_meas t, thr_sub t, fun _ => ?_⟩, ?_⟩
    · apply setIntegral_nonpos (measurableSet_Icc.diff (thr_meas t))
      intro θ hθ
      rw [h5.1 θ hθ.1]
      by_contra hc
      exact hθ.2 ⟨hθ.1, mem_Ici.mpr (by linarith [htI.2, not_le.mp hc])⟩
    · unfold Env.J
      have hptpos : 0 < pt := by linarith
      rw [int_u_sec5 E h5 (thr_meas t) (thr_sub t),
        acc_sec5 E hE h5 (thr_meas t) (thr_sub t) hptpos, hat,
        show δ * pt / pt = δ by field_simp]
      apply mul_pos (by positivity)
      rw [measureReal_def]
      apply ENNReal.toReal_pos _ (measure_ne_top _ _)
      have : {l | l ∈ E.Λ ∧ δ ≤ l} = E.Λ ∩ Ici δ := rfl
      rw [this, F_Λ_inter E hE _ measurableSet_Ici]; exact hn1.ne'

end UnanimousConsent

open UnanimousConsent

theorem solution (E : Env) (hE : E.Standing) (h5 : E.IsSec5) :
    (E.F (Ici (priorMean E.G)) = 0 →
      E.SolvesPStar ∅ ∧ ∀ Θ₁, E.PStarFeasible Θ₁ → 0 < E.G Θ₁ →
        E.F {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} = 0) ∧
    (0 < E.F (Ici (priorMean E.G)) →
      (∃ Θ₁, E.SolvesPStar Θ₁) ∧
        ∀ Θ₁, E.SolvesPStar Θ₁ → ∃ t ∈ stateSpace, E.G (symmDiff Θ₁ (thresholdSet t)) = 0) := by
  have := hE.G_prob
  have := hE.F_prob
  have hFΛ : E.F E.Λ = 1 := by
    have h := F_Λ_inter E hE univ MeasurableSet.univ
    rw [inter_univ, measure_univ] at h; exact h
  have hJ0 : E.J ∅ = 0 := by unfold Env.J; simp
  have hfeas0 : E.PStarFeasible ∅ := ⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩
  -- mean of a positive-mass feasible set
  have key_mean : ∀ Θ₁, E.PStarFeasible Θ₁ → 0 < E.G Θ₁ →
      priorMean E.G ≤ ∫ θ in Θ₁, θ ∂E.G := by
    intro Θ₁ ⟨hm, hsub, hic⟩ hG
    have hne : Θ₁ ≠ ∅ := by rintro rfl; simp at hG
    have h := hic hne
    rw [compl_int E hE hm hsub, int_Θ_u E hE h5, int_u_sec5 E h5 hm hsub] at h
    linarith
  refine ⟨fun hF0 => ?_, fun hF => ?_⟩
  · have hm0 : 0 < priorMean E.G := by
      by_contra h
      push Not at h
      have : E.Λ ⊆ Ici (priorMean E.G) := fun l hl => le_of_lt (lt_of_le_of_lt h (h5.2.2 l hl))
      have := measure_mono (μ := E.F) this
      rw [hF0, hFΛ] at this; simp at this
    have hacc0 : ∀ Θ₁, E.PStarFeasible Θ₁ → 0 < E.G Θ₁ →
        E.F {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} = 0 := by
      intro Θ₁ hf hG
      have hp : 0 < E.G.real Θ₁ := ENNReal.toReal_pos hG.ne' (measure_ne_top _ _)
      have hp1 : E.G.real Θ₁ ≤ 1 := measureReal_le_one
      have hM := key_mean Θ₁ hf hG
      rw [acc_sec5 E hE h5 hf.1 hf.2.1 hp]
      apply measure_mono_null _ hF0
      rintro l ⟨_, hl⟩
      simp only [mem_Ici]
      refine le_trans ?_ hl
      rw [le_div_iff₀ hp]
      nlinarith
    refine ⟨⟨hfeas0, fun Θ' hΘ' => ?_⟩, hacc0⟩
    rw [hJ0]
    unfold Env.J
    rcases (zero_le : (0:ENNReal) ≤ E.G Θ').lt_or_eq with hG | hG
    · rw [measureReal_def, hacc0 Θ' hΘ' hG]; simp
    · rw [setIntegral_measure_zero _ hG.symm]; simp
  · obtain ⟨ts, htsK, hmax⟩ := max_thr_gen E hE h5.1
    have hJts : 0 ≤ E.J (thresholdSet ts) := mul_nonneg htsK.2.2 measureReal_nonneg
    have hsol : E.SolvesPStar (thresholdSet ts) := by
      refine ⟨⟨thr_meas ts, thr_sub ts, fun _ => htsK.2.1⟩, fun Θ' hΘ' => ?_⟩
      rcases le_or_gt (E.J Θ') 0 with h | h
      · exact h.trans hJts
      · obtain ⟨t0, ht0K, hle, -⟩ := dom_sec5 E hE h5 Θ' hΘ' h
        exact hle.trans (hmax t0 ht0K)
    refine ⟨⟨_, hsol⟩, fun Θs hΘs => ?_⟩
    have hJs0 : 0 ≤ E.J Θs := hJ0 ▸ hΘs.2 ∅ hfeas0
    rcases hJs0.lt_or_eq with hpos | hzero
    · obtain ⟨t0, ht0K, hle, heq⟩ := dom_sec5 E hE h5 Θs hΘs.1 hpos
      refine ⟨t0, ht0K.1, heq ?_⟩
      exact hΘs.2 _ ⟨thr_meas t0, thr_sub t0, fun _ => ht0K.2.1⟩
    · -- optimal value zero: Θs is null
      have hnull : E.G Θs = 0 := by
        by_contra hG
        have hGpos : 0 < E.G Θs := pos_iff_ne_zero.mpr hG
        obtain ⟨hm, hsub, -⟩ := hΘs.1
        have hp : 0 < E.G.real Θs := ENNReal.toReal_pos hG (measure_ne_top _ _)
        set M := ∫ θ in Θs, θ ∂E.G with hM
        have hJs : E.J Θs = M * E.F.real {l | l ∈ E.Λ ∧ M / E.G.real Θs ≤ l} := by
          unfold Env.J; rw [int_u_sec5 E h5 hm hsub, acc_sec5 E hE h5 hm hsub hp]
        have hM0 : 0 ≤ M := by
          by_contra hneg
          push Not at hneg
          have hall : {l | l ∈ E.Λ ∧ M / E.G.real Θs ≤ l} = E.Λ := by
            ext l; simp only [mem_setOf_eq, and_iff_left_iff_imp]
            intro hl
            exact le_of_lt (lt_trans (div_neg_of_neg_of_pos hneg hp) (h5.2.2 l hl))
          rw [hall, measureReal_def, hFΛ] at hJs
          simp at hJs; linarith
        have hposΘ : 0 < E.G (stateSpace ∩ Ioi 0) := by
          by_contra h0
          have h0' : E.G (stateSpace ∩ Ioi 0) = 0 := by simpa using h0
          have hle : ∀ᵐ θ ∂E.G.restrict Θs, θ ≤ 0 := by
            rw [ae_restrict_iff' hm]
            have : ∀ᵐ θ ∂E.G, θ ∉ stateSpace ∩ Ioi 0 := by
              rw [ae_iff]; push Not; exact h0'
            filter_upwards [this] with θ hθ hθs
            by_contra hc
            exact hθ ⟨hsub hθs, not_le.mp hc⟩
          have hMle : M ≤ 0 := setIntegral_nonpos_of_ae_restrict hle |>.trans_eq' rfl |> fun h => by
            simpa [hM] using (integral_nonpos_of_ae hle)
          have hMz : M = 0 := le_antisymm hMle hM0
          have hint0 : ∫ θ in Θs, (-θ) ∂E.G = 0 := by rw [integral_neg, ← hM, hMz, neg_zero]
          have hsupp : E.G (Function.support (fun θ : ℝ => -θ) ∩ Θs) = 0 := by
            by_contra hc
            have := (setIntegral_pos_iff_support_of_nonneg_ae (μ := E.G) (s := Θs)
              (f := fun θ : ℝ => -θ) (by filter_upwards [hle] with θ hθ; simp; linarith)
              (id_integrable E hE).neg.integrableOn).mpr (pos_iff_ne_zero.mpr hc)
            linarith
          have hsing : E.G {0} = 0 := hE.G_density Real.volume_singleton
          have : Θs ⊆ (Function.support (fun θ : ℝ => -θ) ∩ Θs) ∪ {0} := by
            intro θ hθ
            by_cases h : θ = 0
            · exact Or.inr h
            · exact Or.inl ⟨by simpa using h, hθ⟩
          exact hG (measure_mono_null this (measure_union_null hsupp hsing))
        obtain ⟨Θ', hΘ', hJ'⟩ := pos_sec5 E hE h5 hF hposΘ
        have := hΘs.2 Θ' hΘ'
        linarith
      refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      have h1 : E.G (thresholdSet 1) = 0 := by
        apply measure_mono_null _ (hE.G_density (Real.volume_singleton (a := (1:ℝ))))
        intro θ hθ
        exact le_antisymm hθ.1.2 hθ.2
      rw [symmDiff_def]
      exact measure_union_null (measure_mono_null diff_subset hnull)
        (measure_mono_null diff_subset h1)
