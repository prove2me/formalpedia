-- Prove2me | solution 1 for UnanimousConsent.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:20:26.29948+00:00
-- url     : https://prove2.me/submissions/af9f93c8-b944-4411-97e3-71c3ec8910fc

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


lemma tail_u_nonneg (E : Env) (hu : E.UIsState) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ θ in thresholdSet t, E.u θ ∂E.G := by
  apply setIntegral_nonneg (thr_meas t)
  intro θ hθ; rw [hu θ hθ.1]; exact ht.trans hθ.2

lemma max_thr (E : Env) (hE : E.Standing) (hu : E.UIsState) :
    ∃ ts ∈ {t ∈ Icc (0:ℝ) 1 | ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G ≤ 0},
      ∀ t ∈ {t ∈ Icc (0:ℝ) 1 | ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G ≤ 0},
        E.J (thresholdSet t) ≤ E.J (thresholdSet ts) := by
  have := hE.G_prob
  have := hE.F_prob
  set K := {t ∈ Icc (0:ℝ) 1 | ∫ θ in stateSpace \ thresholdSet t, E.u θ ∂E.G ≤ 0} with hK
  obtain ⟨Cu, hCu⟩ := hE.u_bdd
  obtain ⟨Cv, hCv⟩ := hE.v_bdd
  set a : ℝ → ℝ := fun t => ∫ θ in thresholdSet t, E.u θ ∂E.G with ha
  have ha_cont : Continuous a := cont_tail E hE hE.u_meas hCu
  have hK0 : (0:ℝ) ∈ K := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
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
    exact isClosed_le hc continuous_const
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
  have hτ0 : ∀ n, 0 ≤ τ n := fun n => (hxK (φ n)).1.1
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
    apply mul_le_mul_of_nonneg_left _ (tail_u_nonneg E hu (hτ0 n))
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
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (tail_u_nonneg E hu htsK.1.1)
    _ = E.J (thresholdSet ts) := rfl

end UnanimousConsent

open UnanimousConsent

theorem solution (E : Env) (hE : E.Standing) (hu : E.UIsState) (hpos : E.PositivelyAligned) :
    ∃ t : ℝ, 0 ≤ t ∧ E.SolvesPStar (thresholdSet t) := by
  obtain ⟨ts, htsK, hmax⟩ := max_thr E hE hu
  refine ⟨ts, htsK.1.1, ⟨thr_meas ts, thr_sub ts, fun _ => htsK.2⟩, fun Θ' hΘ' => ?_⟩
  have hJ0 : 0 ≤ E.J (thresholdSet ts) :=
    mul_nonneg (tail_u_nonneg E hu htsK.1.1) measureReal_nonneg
  rcases reduce_thr E hE hu hpos Θ' hΘ' with h | ⟨t, ht, hic, hle⟩
  · exact h.trans hJ0
  · exact hle.trans (hmax t ⟨ht, hic⟩)
