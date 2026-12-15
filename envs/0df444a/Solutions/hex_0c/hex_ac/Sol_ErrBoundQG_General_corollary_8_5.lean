-- Prove2me | solution 1 for ErrBoundQG.General.corollary_8_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:32:53.432992+00:00
-- url     : https://prove2.me/submissions/4121e445-77e8-4b4e-b743-329d86cf6d7b

import Mathlib
import Definitions.hex_69.hex_c2.Def_ErrBoundQG_General_Setting

open scoped InnerProductSpace
open Filter Topology
open ErrBoundQG.General

lemma proxNormal85 {m : ℕ} (Q : Set (ErrBoundQG.ProxLin.En m)) (p q : ErrBoundQG.ProxLin.En m)
    (hq : q ∈ Q) (hnear : ∀ q' ∈ Q, ‖p - q‖ ≤ ‖p - q'‖) (s : ℝ) (hs : 0 < s) :
    s • (p - q) ∈ limSubdiff (indicatorFun Q) q := by
  have hfin : IsFiniteAt (indicatorFun Q) q := by
    simp [IsFiniteAt, indicatorFun, hq]
  have hprox : s • (p - q) ∈ proxSubdiff (indicatorFun Q) q := by
    refine ⟨hfin, Set.univ, univ_mem, s, hs, ?_⟩
    intro x _
    by_cases hx : x ∈ Q
    · simp only [indicatorFun, hq, hx, if_true, zero_add]
      rw [EReal.coe_nonpos]
      have h1 := hnear x hx
      have h2 : p - x = (p - q) - (x - q) := by abel
      rw [h2] at h1
      have h3 : ‖p - q‖ ^ 2 ≤ ‖(p - q) - (x - q)‖ ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 := norm_sub_sq_real (p - q) (x - q)
      rw [real_inner_smul_left]
      nlinarith
    · simp [indicatorFun, hx]
  refine ⟨hfin, fun _ => q, fun _ => s • (p - q), fun _ => hprox, tendsto_const_nhds,
    tendsto_const_nhds, tendsto_const_nhds⟩

lemma step1_85 {n m : ℕ} (F : ErrBoundQG.ProxLin.En n → ErrBoundQG.ProxLin.En m) (hF : ContDiff ℝ 1 F)
    (Q : Set (ErrBoundQG.ProxLin.En m)) (xbar : ErrBoundQG.ProxLin.En n)
    (htr : TransverseSet F Q xbar) :
    ∃ ρ > 0, ∃ κ > 0, ∀ z, ‖z - xbar‖ ≤ ρ → ∀ p q, q ∈ Q → ‖q - F xbar‖ ≤ ρ →
      (∀ q' ∈ Q, ‖p - q‖ ≤ ‖p - q'‖) → p ≠ q →
        κ * ‖p - q‖ ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ F z) (p - q)‖ := by
  by_contra H
  push Not at H
  have H' : ∀ k : ℕ, ∃ z, ‖z - xbar‖ ≤ 1 / ((k : ℝ) + 1) ∧ ∃ p q, q ∈ Q ∧
      ‖q - F xbar‖ ≤ 1 / ((k : ℝ) + 1) ∧ (∀ q' ∈ Q, ‖p - q‖ ≤ ‖p - q'‖) ∧ p ≠ q ∧
      ‖ContinuousLinearMap.adjoint (fderiv ℝ F z) (p - q)‖ < 1 / ((k : ℝ) + 1) * ‖p - q‖ :=
    fun k => H _ (by positivity) _ (by positivity)
  choose z hz p q hqQ hqF hnear hpq hsmall using H'
  set w : ℕ → ErrBoundQG.ProxLin.En m := fun k => ‖p k - q k‖⁻¹ • (p k - q k) with hw
  have hpos : ∀ k, 0 < ‖p k - q k‖ := fun k => norm_pos_iff.mpr (sub_ne_zero.mpr (hpq k))
  have hwn : ∀ k, ‖w k‖ = 1 := by
    intro k; simp only [hw]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne']
  have hwS : ∀ k, w k ∈ Metric.sphere (0 : ErrBoundQG.ProxLin.En m) 1 := by
    intro k; simp [hwn k]
  obtain ⟨w0, hw0S, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ErrBoundQG.ProxLin.En m) 1).tendsto_subseq hwS
  have hk0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzlim : Tendsto z atTop (𝓝 xbar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hz hk0
  have hqlim : Tendsto q atTop (𝓝 (F xbar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hqF hk0
  -- adjoint applied converges
  have hcont : Continuous (fun x => ContinuousLinearMap.adjoint (fderiv ℝ F x)) :=
    (LinearIsometryEquiv.continuous _).comp (hF.continuous_fderiv (by norm_num))
  have hT : Tendsto (fun k => ContinuousLinearMap.adjoint (fderiv ℝ F (z (φ k))) (w (φ k))) atTop
      (𝓝 (ContinuousLinearMap.adjoint (fderiv ℝ F xbar) w0)) := by
    have h1 : Tendsto (fun k => ContinuousLinearMap.adjoint (fderiv ℝ F (z (φ k)))) atTop
        (𝓝 (ContinuousLinearMap.adjoint (fderiv ℝ F xbar))) :=
      (hcont.tendsto xbar).comp (hzlim.comp hφ.tendsto_atTop)
    have := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ErrBoundQG.ProxLin.En m)
      (F := ErrBoundQG.ProxLin.En n)).continuous.tendsto _).comp (h1.prodMk_nhds hlim)
    exact this
  have hT0 : Tendsto (fun k => ContinuousLinearMap.adjoint (fderiv ℝ F (z (φ k))) (w (φ k))) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (hk0.comp hφ.tendsto_atTop)
    simp only [hw, map_smul, norm_smul, norm_inv, norm_norm, Function.comp]
    have := hsmall (φ k)
    rw [inv_mul_le_iff₀ (hpos _)]
    linarith
  have hker : ContinuousLinearMap.adjoint (fderiv ℝ F xbar) w0 = 0 := tendsto_nhds_unique hT hT0
  have hhor : w0 ∈ horizonSubdiff (indicatorFun Q) (F xbar) := by
    refine ⟨htr.1, fun i => q (φ i), fun i => ((i : ℝ) + 1) • w (φ i), fun i => 1 / ((i : ℝ) + 1),
      ?_, ?_, ?_, hk0, hqlim.comp hφ.tendsto_atTop, ?_, ?_⟩
    · intro i
      simp only [hw, smul_smul]
      exact proxNormal85 Q _ _ (hqQ _) (hnear _) _ (by have := hpos (φ i); positivity)
    · intro i; positivity
    · intro i j hij
      apply one_div_le_one_div_of_le (by positivity)
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    · have hfin := htr.1
      have hQx : F xbar ∈ Q := by
        by_contra hc; apply hfin.1; simp [indicatorFun, hc]
      have : ∀ i, indicatorFun Q (q (φ i)) = indicatorFun Q (F xbar) := by
        intro i; simp [indicatorFun, hqQ, hQx]
      simp only [this]; exact tendsto_const_nhds
    · have : ∀ i : ℕ, (1 / ((i : ℝ) + 1)) • (((i : ℝ) + 1) • w (φ i)) = w (φ i) := by
        intro i; rw [smul_smul, one_div, inv_mul_cancel₀ (by positivity), one_smul]
      simp only [this]; exact hlim
  have : w0 ∈ horizonSubdiff (indicatorFun Q) (F xbar) ∩
      {w | ContinuousLinearMap.adjoint (fderiv ℝ F xbar) w = 0} := ⟨hhor, hker⟩
  rw [htr.2] at this
  have h0 : w0 = 0 := this
  rw [h0] at hw0S
  simp at hw0S

lemma minC85 {n m : ℕ} (F : ErrBoundQG.ProxLin.En n → ErrBoundQG.ProxLin.En m) (hF : ContDiff ℝ 1 F)
    (Q : Set (ErrBoundQG.ProxLin.En m)) (hQ : IsClosed Q)
    (A : ErrBoundQG.ProxLin.En n →L[ℝ] ErrBoundQG.ProxLin.En m) (b : ErrBoundQG.ProxLin.En m)
    (κ : ℝ) (hκ : 0 < κ) (x0 : ErrBoundQG.ProxLin.En n) (q0 : ErrBoundQG.ProxLin.En m) (hq0 : q0 ∈ Q)
    (hstep : ∀ z q, ‖z - x0‖ ≤ ‖F x0 + (A x0 + b) - q0‖ / κ → q ∈ Q →
      ‖F z + (A z + b) - q‖ ≤ ‖F x0 + (A x0 + b) - q0‖ →
      (∀ q' ∈ Q, ‖F z + (A z + b) - q‖ ≤ ‖F z + (A z + b) - q'‖) → F z + (A z + b) ≠ q →
      ∃ d, ⟪F z + (A z + b) - q, fderiv ℝ F z d + A d⟫_ℝ < -κ * ‖d‖ * ‖F z + (A z + b) - q‖) :
    ∃ z, F z + (A z + b) ∈ Q ∧ ‖x0 - z‖ ≤ ‖F x0 + (A x0 + b) - q0‖ / κ := by
  set g : ErrBoundQG.ProxLin.En n → ErrBoundQG.ProxLin.En m := fun z => F z + (A z + b) with hg
  have hgd : ∀ z, HasFDerivAt g (fderiv ℝ F z + A) z := by
    intro z
    have h1 : HasFDerivAt F (fderiv ℝ F z) z :=
      ((hF.differentiable (by norm_num)) z).hasFDerivAt
    exact h1.add (A.hasFDerivAt.add_const b)
  have hgc : Continuous g := by
    have : Continuous F := hF.continuous
    simp only [hg]; fun_prop
  set ρ0 := ‖g x0 - q0‖ with hρ0
  let Ψ : ErrBoundQG.ProxLin.En n × ErrBoundQG.ProxLin.En m → ℝ :=
    fun p => ‖g p.1 - p.2‖ + κ * ‖p.1 - x0‖
  have hΨc : Continuous Ψ := by fun_prop
  let K := {p : ErrBoundQG.ProxLin.En n × ErrBoundQG.ProxLin.En m | p.2 ∈ Q} ∩ {p | Ψ p ≤ ρ0}
  have hKc : IsClosed K := (hQ.preimage continuous_snd).inter (isClosed_le hΨc continuous_const)
  have hzb : ∀ p ∈ K, ‖p.1 - x0‖ ≤ ρ0 / κ := by
    intro p hp
    have h1 : Ψ p ≤ ρ0 := hp.2
    have h2 : 0 ≤ ‖g p.1 - p.2‖ := norm_nonneg _
    rw [le_div_iff₀ hκ]; simp only [Ψ] at h1; linarith
  have hres : ∀ p ∈ K, ‖g p.1 - p.2‖ ≤ ρ0 := by
    intro p hp
    have h1 : Ψ p ≤ ρ0 := hp.2
    have h2 : 0 ≤ κ * ‖p.1 - x0‖ := by positivity
    simp only [Ψ] at h1; linarith
  obtain ⟨M, hM⟩ := (((isCompact_closedBall x0 (ρ0 / κ)).image hgc).isBounded).subset_closedBall 0
  have hKsub : K ⊆ Metric.closedBall x0 (ρ0 / κ) ×ˢ Metric.closedBall 0 (M + ρ0) := by
    intro p hp
    refine ⟨by simpa [dist_eq_norm] using hzb p hp, ?_⟩
    have h1 : g p.1 ∈ Metric.closedBall 0 M :=
      hM ⟨p.1, by simpa [dist_eq_norm] using hzb p hp, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
    have h2 := hres p hp
    have : p.2 = g p.1 - (g p.1 - p.2) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have hKcpt : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset hKc hKsub
  have hx0K : (x0, q0) ∈ K := ⟨hq0, by simp [Ψ, hρ0]⟩
  obtain ⟨p, hpK, hpmin⟩ := hKcpt.exists_isMinOn ⟨_, hx0K⟩ hΨc.continuousOn
  have hpz := hzb p hpK
  by_cases hρ : g p.1 = p.2
  · refine ⟨p.1, ?_, by rw [norm_sub_rev]; exact hpz⟩
    show g p.1 ∈ Q
    rw [hρ]; exact hpK.1
  · exfalso
    have hpΨ : Ψ p ≤ ρ0 := hpK.2
    have hnear : ∀ q' ∈ Q, ‖g p.1 - p.2‖ ≤ ‖g p.1 - q'‖ := by
      intro q' hq'
      by_contra hc
      push Not at hc
      have hmem : (p.1, q') ∈ K := ⟨hq', by show Ψ _ ≤ ρ0; simp only [Ψ] at hpΨ ⊢; linarith⟩
      have h9 : Ψ p ≤ Ψ (p.1, q') := hpmin hmem
      simp only [Ψ] at h9; linarith
    obtain ⟨d, hd⟩ := hstep p.1 p.2 hpz hpK.1 (hres p hpK) hnear hρ
    set N0 := ‖g p.1 - p.2‖ with hN0
    have hN0pos : 0 < N0 := norm_pos_iff.mpr (sub_ne_zero.mpr hρ)
    set D := ⟪g p.1 - p.2, fderiv ℝ F p.1 d + A d⟫_ℝ with hD
    let f : ℝ → ℝ := fun t => ‖g (p.1 + t • d) - p.2‖ ^ 2
    have hline : HasDerivAt (fun t : ℝ => p.1 + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p.1
    have hgl : HasDerivAt (fun t : ℝ => g (p.1 + t • d)) ((fderiv ℝ F p.1 + A) d) 0 := by
      have := (hgd p.1).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      exact this
    have hf : HasDerivAt f (2 * D) 0 := by
      have := (hgl.sub_const p.2).norm_sq
      simpa [f, hD] using this
    have hslope := hasDerivAt_iff_tendsto_slope.mp hf
    have hslope' : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 (2 * D)) :=
      hslope.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope f 0 t < -2 * κ * ‖d‖ * N0 :=
      hslope'.eventually (gt_mem_nhds (by linarith))
    have hc : 0 < N0 / (κ * ‖d‖ + 1) := by positivity
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < N0 / (κ * ‖d‖ + 1) :=
      nhdsWithin_le_nhds (gt_mem_nhds hc)
    have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht1, ht2, ht3⟩ := (hev1.and (hev2.and hev3)).exists
    have hf0 : f 0 = N0 ^ 2 := by simp [f, hN0]
    have hft : f t < N0 ^ 2 - 2 * κ * ‖d‖ * N0 * t := by
      rw [slope_def_field, sub_zero, div_lt_iff₀ ht3, hf0] at ht1
      linarith
    have hkt : κ * t * ‖d‖ < N0 := by
      rw [lt_div_iff₀ (by positivity)] at ht2
      have : 0 ≤ ‖d‖ := norm_nonneg _
      nlinarith
    have hNt : ‖g (p.1 + t • d) - p.2‖ < N0 - κ * t * ‖d‖ := by
      have h1 : ‖g (p.1 + t • d) - p.2‖ ^ 2 < (N0 - κ * t * ‖d‖) ^ 2 := by
        have : f t = ‖g (p.1 + t • d) - p.2‖ ^ 2 := rfl
        rw [this] at hft
        nlinarith [sq_nonneg (κ * t * ‖d‖)]
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) h1
    have hdz : ‖p.1 + t • d - x0‖ ≤ ‖p.1 - x0‖ + t * ‖d‖ := by
      have : p.1 + t • d - x0 = (p.1 - x0) + t • d := by abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht3.le]
    have hlt : Ψ (p.1 + t • d, p.2) < Ψ p := by
      simp only [Ψ]
      have : κ * ‖p.1 + t • d - x0‖ ≤ κ * (‖p.1 - x0‖ + t * ‖d‖) :=
        mul_le_mul_of_nonneg_left hdz hκ.le
      rw [← hN0]; nlinarith
    have hmem : (p.1 + t • d, p.2) ∈ K := ⟨hpK.1, by show Ψ _ ≤ ρ0; linarith⟩
    have h9 : Ψ p ≤ Ψ (p.1 + t • d, p.2) := hpmin hmem
    linarith

theorem solution {n m : ℕ} (F : ErrBoundQG.ProxLin.En n → ErrBoundQG.ProxLin.En m) (hF : ContDiff ℝ 1 F)
    (Q : Set (ErrBoundQG.ProxLin.En m)) (hQ : IsClosed Q) (xbar : ErrBoundQG.ProxLin.En n)
    (htr : TransverseSet F Q xbar) (hFx : F xbar ∈ Q) :
    ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∃ X ∈ 𝓝 xbar,
      ∀ x ∈ X, ∀ (A : ErrBoundQG.ProxLin.En n →L[ℝ] ErrBoundQG.ProxLin.En m) (b : ErrBoundQG.ProxLin.En m), ‖A‖ < ε → ‖A xbar + b‖ < ε →
        ∃ z : ErrBoundQG.ProxLin.En n, F z + (A z + b) ∈ Q ∧
          ‖x - z‖ ≤ γ * Metric.infDist (F x + (A x + b)) Q := by
  obtain ⟨ρ, hρ, κ1, hκ1, hst⟩ := step1_85 F hF Q xbar htr
  obtain ⟨δ1, hδ1, hFc⟩ := Metric.continuousAt_iff.mp (hF.continuous.continuousAt (x := xbar))
    (ρ / 4) (by positivity)
  set ρ1 := min (δ1 / 2) (ρ / 4) with hρ1
  have hρ1pos : 0 < ρ1 := lt_min (by positivity) (by positivity)
  have hρ1a : ρ1 ≤ δ1 / 2 := min_le_left _ _
  have hρ1b : ρ1 ≤ ρ / 4 := min_le_right _ _
  set κ := κ1 / 2 with hκ
  have hκpos : 0 < κ := by positivity
  set δ := min (κ * ρ1 / 2) (ρ / 8) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδa : δ ≤ κ * ρ1 / 2 := min_le_left _ _
  have hδb : δ ≤ ρ / 8 := min_le_right _ _
  set ε := min (min (κ1 / 4) δ) 1 with hε
  have hεpos : 0 < ε := lt_min (lt_min (by positivity) hδpos) one_pos
  have hε1 : ε ≤ κ1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ 1 := min_le_right _ _
  refine ⟨ε, 1 / κ + ρ1 / δ, hεpos, by positivity, Metric.ball xbar (ρ1 / 2),
    Metric.ball_mem_nhds _ (by positivity), ?_⟩
  intro x hx A b hA hAb
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have claim : ∀ x0, ‖x0 - xbar‖ ≤ ρ1 / 2 → ∀ q0 ∈ Q, ‖F x0 + (A x0 + b) - q0‖ ≤ δ →
      ∃ z, F z + (A z + b) ∈ Q ∧ ‖x0 - z‖ ≤ ‖F x0 + (A x0 + b) - q0‖ / κ := by
    intro x0 hx0 q0 hq0 hρ0
    apply minC85 F hF Q hQ A b κ hκpos x0 q0 hq0
    intro z q hz hq hzq hnear hne
    have hz1 : ‖z - x0‖ ≤ ρ1 / 2 := by
      refine hz.trans ?_
      rw [div_le_iff₀ hκpos]; nlinarith
    have hzx : ‖z - xbar‖ ≤ ρ1 := by
      have : z - xbar = (z - x0) + (x0 - xbar) := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have hFz : ‖F z - F xbar‖ < ρ / 4 := by
      have := hFc (x := z) (by rw [dist_eq_norm]; linarith)
      rwa [dist_eq_norm] at this
    have hAz : ‖A z + b‖ ≤ ρ / 4 + ρ / 8 := by
      have : A z + b = A (z - xbar) + (A xbar + b) := by rw [map_sub]; abel
      rw [this]
      have h1 : ‖A (z - xbar)‖ ≤ ‖A‖ * ‖z - xbar‖ := A.le_opNorm _
      have h2 : ‖A‖ * ‖z - xbar‖ ≤ 1 * ρ1 :=
        mul_le_mul (hA.le.trans hε3) hzx (norm_nonneg _) zero_le_one
      exact (norm_add_le _ _).trans (by linarith)
    have hqF : ‖q - F xbar‖ ≤ ρ := by
      have : q - F xbar = -(F z + (A z + b) - q) + (F z - F xbar) + (A z + b) := by abel
      rw [this]
      have e1 := norm_add_le (-(F z + (A z + b) - q) + (F z - F xbar)) (A z + b)
      have e2 := norm_add_le (-(F z + (A z + b) - q)) (F z - F xbar)
      rw [norm_neg] at e2
      linarith
    have hmain := hst z (by linarith) (F z + (A z + b)) q hq hqF hnear hne
    set w := F z + (A z + b) - q with hw
    set u := ContinuousLinearMap.adjoint (fderiv ℝ F z) w + ContinuousLinearMap.adjoint A w with hu
    have hAw : ‖ContinuousLinearMap.adjoint A w‖ ≤ ‖A‖ * ‖w‖ := by
      have := (ContinuousLinearMap.adjoint A).le_opNorm w
      rwa [LinearIsometryEquiv.norm_map] at this
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hun : κ * ‖w‖ < ‖u‖ := by
      have h1 : ‖ContinuousLinearMap.adjoint (fderiv ℝ F z) w‖ ≤ ‖u‖ + ‖ContinuousLinearMap.adjoint A w‖ := by
        have : ContinuousLinearMap.adjoint (fderiv ℝ F z) w = u - ContinuousLinearMap.adjoint A w := by
          rw [hu]; abel
        rw [this]; exact norm_sub_le _ _
      have h2 : ‖A‖ * ‖w‖ ≤ κ1 / 4 * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hA.le.trans hε1) (norm_nonneg _)
      rw [hκ]; nlinarith
    refine ⟨-u, ?_⟩
    have hin : ⟪w, fderiv ℝ F z (-u) + A (-u)⟫_ℝ = -‖u‖ ^ 2 := by
      rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.adjoint_inner_left, ← inner_add_left, ← hu, inner_neg_right,
        real_inner_self_eq_norm_sq]
    rw [hin, norm_neg]
    have hupos : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hun
    nlinarith [mul_lt_mul_of_pos_right hun hupos]
  have hQne : Q.Nonempty := ⟨_, hFx⟩
  obtain ⟨q0, hq0Q, hq0d⟩ := hQ.exists_infDist_eq_dist hQne (F x + (A x + b))
  rw [hq0d, dist_eq_norm]
  by_cases hcase : ‖F x + (A x + b) - q0‖ ≤ δ
  · obtain ⟨z, hzQ, hz⟩ := claim x hx.le q0 hq0Q hcase
    refine ⟨z, hzQ, hz.trans ?_⟩
    rw [div_eq_inv_mul, one_div]
    have := norm_nonneg (F x + (A x + b) - q0)
    have : 0 ≤ ρ1 / δ := by positivity
    nlinarith
  · push Not at hcase
    have hres : ‖F xbar + (A xbar + b) - F xbar‖ = ‖A xbar + b‖ := by congr 1; abel
    obtain ⟨z, hzQ, hz⟩ := claim xbar (by simp; positivity) (F xbar) hFx (by rw [hres]; linarith)
    refine ⟨z, hzQ, ?_⟩
    rw [hres] at hz
    have hz2 : ‖xbar - z‖ ≤ ρ1 / 2 := by
      refine hz.trans ?_
      rw [div_le_iff₀ hκpos]; nlinarith
    have h1 : ‖x - z‖ ≤ ρ1 := by
      have : x - z = (x - xbar) + (xbar - z) := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have h2 : ρ1 ≤ ρ1 / δ * ‖F x + (A x + b) - q0‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδpos]
      exact mul_le_mul_of_nonneg_left hcase.le hρ1pos.le
    have h3 : 0 ≤ 1 / κ * ‖F x + (A x + b) - q0‖ := by positivity
    rw [add_mul]; linarith
