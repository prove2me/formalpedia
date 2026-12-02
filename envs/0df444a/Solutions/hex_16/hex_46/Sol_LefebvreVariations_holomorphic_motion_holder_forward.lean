-- Prove2me | solution 1 for LefebvreVariations.holomorphic_motion_holder_forward
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T14:03:28.727004+00:00
-- url     : https://prove2.me/submissions/326900c6-db8a-4e3d-ac75-ac77f5a5b605

import Mathlib

open Topology Set Function Filter Bornology Metric MeasureTheory

section HolomorphicMotionHelpers

/-! ## 1. 1D second-derivative test and real Laplacian operator on `ℂ` -/

private lemma isLocalMax_second_deriv_nonpos {F F' : ℝ → ℝ} {d₂ : ℝ}
    (hmax : IsLocalMax F 0)
    (hF : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (F' t) t)
    (hF' : HasDerivAt F' d₂ 0) : d₂ ≤ 0 := by
  have h0 : F' 0 = 0 := hmax.hasDerivAt_eq_zero hF.self_of_nhds
  by_contra hpos
  push Not at hpos
  have hslope : Filter.Tendsto (fun t : ℝ => t⁻¹ * (F' t - F' 0)) (𝓝[≠] 0) (𝓝 d₂) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hF'
  have hslope_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * (F' t - F' 0) :=
    hslope.eventually (lt_mem_nhds hpos)
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      (t ≠ 0 → 0 < t⁻¹ * (F' t - F' 0)) ∧ HasDerivAt F (F' t) t ∧ F t ≤ F 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < t⁻¹ * (F' t - F' 0) :=
      eventually_nhdsWithin_iff.mp hslope_pos
    exact h1.and (hF.and hmax)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hF_cont : ContinuousOn F (Set.Icc 0 (ε / 2)) := fun x hx => by
    have hx_ball : x ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
      linarith [hx.2]
    exact (hball x hx_ball).2.1.continuousAt.continuousWithinAt
  have hF_deriv : ∀ x ∈ Set.Ioo 0 (ε / 2), HasDerivAt F (F' x) x := fun x hx => by
    have hx_ball : x ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]
      linarith [hx.2]
    exact (hball x hx_ball).2.1
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope F F' (half_pos hε) hF_cont hF_deriv
  have hc_ball : c ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hc.1]
    linarith [hc.2]
  have hc_pos : 0 < c⁻¹ * (F' c - F' 0) := (hball c hc_ball).1 hc.1.ne'
  rw [h0, sub_zero] at hc_pos
  have hF'_pos : 0 < F' c := by
    nlinarith [inv_pos.mpr hc.1]
  have hle : F (ε / 2) ≤ F 0 := by
    have h_ball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    exact (hball (ε / 2) h_ball).2.2
  have h_sub_pos : 0 < (F (ε / 2) - F 0) / (ε / 2 - 0) := by
    rw [← hslope_eq]; exact hF'_pos
  have h_sub_nonpos : (F (ε / 2) - F 0) / (ε / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith [half_pos hε])
  linarith

private def HasLaplacianAt (Φ : ℂ → ℝ) (z₀ : ℂ) (L : ℝ) : Prop :=
  ∃ (D₁ D₂ : ℝ → ℝ) (d₁ d₂ : ℝ),
    (∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => Φ (z₀ + (t : ℂ))) (D₁ x) x) ∧
    HasDerivAt D₁ d₁ 0 ∧
    (∀ᶠ y in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => Φ (z₀ + Complex.I * (t : ℂ))) (D₂ y) y) ∧
    HasDerivAt D₂ d₂ 0 ∧
    d₁ + d₂ = L

private lemma tendsto_line_zero (z₀ v : ℂ) :
    Filter.Tendsto (fun t : ℝ => z₀ + v * (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 z₀) := by
  have hcont : ContinuousAt (fun t : ℝ => z₀ + v * (t : ℂ)) 0 :=
    continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
  simpa using hcont.tendsto

private lemma tendsto_add_ofReal_zero (z₀ : ℂ) :
    Filter.Tendsto (fun x : ℝ => z₀ + (x : ℂ)) (𝓝 (0 : ℝ)) (𝓝 z₀) := by
  have hcont : ContinuousAt (fun x : ℝ => z₀ + (x : ℂ)) 0 :=
    continuousAt_const.add Complex.continuous_ofReal.continuousAt
  simpa using hcont.tendsto

private lemma HasLaplacianAt.nonpos_of_isLocalMax {Φ : ℂ → ℝ} {z₀ : ℂ} {L : ℝ}
    (hL : HasLaplacianAt Φ z₀ L) (hmax : IsLocalMax Φ z₀) : L ≤ 0 := by
  obtain ⟨D₁, D₂, d₁, d₂, h1, hd1, h2, hd2, hsum⟩ := hL
  have hmax1 : IsLocalMax (fun t : ℝ => Φ (z₀ + (t : ℂ))) 0 := by
    have h1_ev : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), Φ (z₀ + (t : ℂ)) ≤ Φ z₀ := (tendsto_add_ofReal_zero z₀).eventually hmax
    simpa [IsLocalMax, IsMaxFilter] using h1_ev
  have hmax2 : IsLocalMax (fun t : ℝ => Φ (z₀ + Complex.I * (t : ℂ))) 0 := by
    have h2_ev : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), Φ (z₀ + Complex.I * (t : ℂ)) ≤ Φ z₀ := (tendsto_line_zero z₀ Complex.I).eventually hmax
    simpa [IsLocalMax, IsMaxFilter] using h2_ev
  have hd1' : d₁ ≤ 0 := isLocalMax_second_deriv_nonpos hmax1 h1 hd1
  have hd2' : d₂ ≤ 0 := isLocalMax_second_deriv_nonpos hmax2 h2 hd2
  linarith

private lemma HasLaplacianAt.const (c : ℝ) (z₀ : ℂ) : HasLaplacianAt (fun _ => c) z₀ 0 :=
  ⟨fun _ => 0, fun _ => 0, 0, 0,
    Filter.Eventually.of_forall fun _ => hasDerivAt_const _ c, hasDerivAt_const 0 (0 : ℝ),
    Filter.Eventually.of_forall fun _ => hasDerivAt_const _ c, hasDerivAt_const 0 (0 : ℝ),
    add_zero 0⟩

private lemma HasLaplacianAt.add {Φ Ψ : ℂ → ℝ} {z₀ : ℂ} {L₁ L₂ : ℝ}
    (h₁ : HasLaplacianAt Φ z₀ L₁) (h₂ : HasLaplacianAt Ψ z₀ L₂) :
    HasLaplacianAt (fun z => Φ z + Ψ z) z₀ (L₁ + L₂) := by
  obtain ⟨D₁, D₂, d₁, d₂, hD₁, hd₁, hD₂, hd₂, hs⟩ := h₁
  obtain ⟨E₁, E₂, e₁, e₂, hE₁, he₁, hE₂, he₂, ht⟩ := h₂
  refine ⟨fun x => D₁ x + E₁ x, fun y => D₂ y + E₂ y, d₁ + e₁, d₂ + e₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hD₁.and hE₁).mono fun x hx => hx.1.add hx.2
  · exact hd₁.add he₁
  · exact (hD₂.and hE₂).mono fun y hy => hy.1.add hy.2
  · exact hd₂.add he₂
  · linarith

private lemma HasLaplacianAt.const_mul (c : ℝ) {Φ : ℂ → ℝ} {z₀ : ℂ} {L : ℝ}
    (h : HasLaplacianAt Φ z₀ L) : HasLaplacianAt (fun z => c * Φ z) z₀ (c * L) := by
  obtain ⟨D₁, D₂, d₁, d₂, hD₁, hd₁, hD₂, hd₂, hs⟩ := h
  refine ⟨fun x => c * D₁ x, fun y => c * D₂ y, c * d₁, c * d₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact hD₁.mono fun x hx => hx.const_mul c
  · exact hd₁.const_mul c
  · exact hD₂.mono fun y hy => hy.const_mul c
  · exact hd₂.const_mul c
  · rw [← mul_add, hs]

private lemma HasLaplacianAt.congr_of_eventuallyEq {Φ Ψ : ℂ → ℝ} {z₀ : ℂ} {L : ℝ}
    (h : HasLaplacianAt Φ z₀ L) (heq : ∀ᶠ z in 𝓝 z₀, Ψ z = Φ z) :
    HasLaplacianAt Ψ z₀ L := by
  obtain ⟨D₁, D₂, d₁, d₂, hD₁, hd₁, hD₂, hd₂, hs⟩ := h
  have heq_ev : ∀ᶠ z in 𝓝 z₀, ∀ᶠ z' in 𝓝 z, Ψ z' = Φ z' := eventually_eventually_nhds.mpr heq
  have heq1 : ∀ᶠ (x : ℝ) in 𝓝 (0 : ℝ), (fun t : ℝ => Ψ (z₀ + (t : ℂ))) =ᶠ[𝓝 x] (fun t : ℝ => Φ (z₀ + (t : ℂ))) := by
    refine ((tendsto_add_ofReal_zero z₀).eventually heq_ev).mono fun x hx => ?_
    exact ((continuousAt_const.add Complex.continuous_ofReal.continuousAt : ContinuousAt (fun t : ℝ => z₀ + (t : ℂ)) x).tendsto).eventually hx
  have heq2 : ∀ᶠ (y : ℝ) in 𝓝 (0 : ℝ), (fun t : ℝ => Ψ (z₀ + Complex.I * (t : ℂ))) =ᶠ[𝓝 y] (fun t : ℝ => Φ (z₀ + Complex.I * (t : ℂ))) := by
    refine ((tendsto_line_zero z₀ Complex.I).eventually heq_ev).mono fun y hy => ?_
    exact ((continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt) : ContinuousAt (fun t : ℝ => z₀ + Complex.I * (t : ℂ)) y).tendsto).eventually hy
  refine ⟨D₁, D₂, d₁, d₂, (hD₁.and heq1).mono fun x hx => hx.1.congr_of_eventuallyEq hx.2,
    hd₁, (hD₂.and heq2).mono fun y hy => hy.1.congr_of_eventuallyEq hy.2, hd₂, hs⟩

private lemma hasDerivAt_complex_line {g : ℂ → ℂ} {s : Set ℂ} (hg : DifferentiableOn ℂ g s)
    (hs : IsOpen s) {z₀ : ℂ} (hz₀ : z₀ ∈ s) (v : ℂ) :
    ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ),
      HasDerivAt (fun x : ℝ => g (z₀ + v * (x : ℂ))) (v * deriv g (z₀ + v * (t : ℂ))) t := by
  have hmem : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), z₀ + v * (t : ℂ) ∈ s := (tendsto_line_zero z₀ v).eventually (hs.mem_nhds hz₀)
  refine hmem.mono fun t ht => ?_
  have hg_at : HasDerivAt g (deriv g (z₀ + v * (t : ℂ))) (z₀ + v * (t : ℂ)) := hg.hasDerivAt (hs.mem_nhds ht)
  have hlin : HasDerivAt (fun z : ℂ => z₀ + v * z) v (t : ℂ) := by simpa using ((hasDerivAt_id (t : ℂ)).const_mul v).const_add z₀
  exact (hg_at.comp (t : ℂ) hlin).comp_ofReal.congr_deriv (mul_comm _ _)
private lemma hasDerivAt_normSq_comp {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun x : ℝ => Complex.normSq (γ x))
      (2 * ((γ t).re * γ'.re + (γ t).im * γ'.im)) t := by
  have hre : HasDerivAt (fun x : ℝ => (γ x).re) γ'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hγ
  have him : HasDerivAt (fun x : ℝ => (γ x).im) γ'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hγ
  have heq : (fun x : ℝ => Complex.normSq (γ x)) =
      fun x : ℝ => (γ x).re * (γ x).re + (γ x).im * (γ x).im := by
    ext x; exact Complex.normSq_apply (γ x)
  rw [heq]
  exact ((hre.mul hre).add (him.mul him)).congr_deriv (by ring)

private lemma HasLaplacianAt.comp_normSq {g : ℂ → ℂ} {s : Set ℂ} {z₀ : ℂ}
    (hg : DifferentiableOn ℂ g s) (hs : IsOpen s) (hz₀ : z₀ ∈ s)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ᶠ t in 𝓝 (Complex.normSq (g z₀)), HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' (φ'' (Complex.normSq (g z₀))) (Complex.normSq (g z₀))) :
    HasLaplacianAt (fun z => φ (Complex.normSq (g z))) z₀
      (4 * Complex.normSq (deriv g z₀) *
        (Complex.normSq (g z₀) * φ'' (Complex.normSq (g z₀)) + φ' (Complex.normSq (g z₀)))) := by
  have hg' : DifferentiableOn ℂ (deriv g) s := hg.deriv hs
  have h1 := hasDerivAt_complex_line hg hs hz₀ 1
  have h2 := hasDerivAt_complex_line hg hs hz₀ Complex.I
  have hg_cont : ContinuousAt g z₀ := hg.continuousOn.continuousAt (hs.mem_nhds hz₀)
  have hφ1 : ∀ᶠ (x : ℝ) in 𝓝 (0 : ℝ), HasDerivAt φ (φ' (Complex.normSq (g (z₀ + (x : ℂ))))) (Complex.normSq (g (z₀ + (x : ℂ)))) :=
    (Complex.continuous_normSq.continuousAt.tendsto.comp (hg_cont.tendsto.comp (tendsto_add_ofReal_zero z₀))).eventually hφ
  have hφ2 : ∀ᶠ (y : ℝ) in 𝓝 (0 : ℝ), HasDerivAt φ (φ' (Complex.normSq (g (z₀ + Complex.I * (y : ℂ))))) (Complex.normSq (g (z₀ + Complex.I * (y : ℂ)))) :=
    (Complex.continuous_normSq.continuousAt.tendsto.comp (hg_cont.tendsto.comp (tendsto_line_zero z₀ Complex.I))).eventually hφ
  let u₁ : ℝ → ℝ := fun x => Complex.normSq (g (z₀ + (x : ℂ)))
  let u₁' : ℝ → ℝ := fun x => 2 * ((g (z₀ + (x : ℂ))).re * (deriv g (z₀ + (x : ℂ))).re + (g (z₀ + (x : ℂ))).im * (deriv g (z₀ + (x : ℂ))).im)
  let u₂ : ℝ → ℝ := fun y => Complex.normSq (g (z₀ + Complex.I * (y : ℂ)))
  let u₂' : ℝ → ℝ := fun y => 2 * ((g (z₀ + Complex.I * (y : ℂ))).re * (Complex.I * deriv g (z₀ + Complex.I * (y : ℂ))).re + (g (z₀ + Complex.I * (y : ℂ))).im * (Complex.I * deriv g (z₀ + Complex.I * (y : ℂ))).im)
  let D₁ : ℝ → ℝ := fun x => φ' (u₁ x) * u₁' x
  let D₂ : ℝ → ℝ := fun y => φ' (u₂ y) * u₂' y
  have hu₁ : ∀ᶠ (x : ℝ) in 𝓝 (0 : ℝ), HasDerivAt u₁ (u₁' x) x :=
    h1.mono fun x hx => hasDerivAt_normSq_comp (by simpa [one_mul] using hx)
  have hu₂ : ∀ᶠ (y : ℝ) in 𝓝 (0 : ℝ), HasDerivAt u₂ (u₂' y) y := h2.mono fun y hy => hasDerivAt_normSq_comp hy
  have hD₁ : ∀ᶠ (x : ℝ) in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => φ (Complex.normSq (g (z₀ + (t : ℂ))))) (D₁ x) x := (hφ1.and hu₁).mono fun x hx => hx.1.comp x hx.2
  have hD₂ : ∀ᶠ (y : ℝ) in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => φ (Complex.normSq (g (z₀ + Complex.I * (t : ℂ))))) (D₂ y) y := (hφ2.and hu₂).mono fun y hy => hy.1.comp y hy.2
  have hg_at : HasDerivAt g (deriv g z₀) z₀ := hg.hasDerivAt (hs.mem_nhds hz₀)
  have hg'_at : HasDerivAt (deriv g) (deriv (deriv g) z₀) z₀ := hg'.hasDerivAt (hs.mem_nhds hz₀)
  have hg_line1 : HasDerivAt (fun x : ℝ => g (z₀ + (x : ℂ))) (deriv g z₀) 0 := by
    have hlin : HasDerivAt (fun z : ℂ => z₀ + z) 1 0 := (hasDerivAt_id 0).const_add z₀
    have hg0 : HasDerivAt g (deriv g z₀) (z₀ + 0) := by simpa using hg_at
    simpa using (hg0.comp 0 hlin).comp_ofReal
  have hg'_line1 : HasDerivAt (fun x : ℝ => deriv g (z₀ + (x : ℂ))) (deriv (deriv g) z₀) 0 := by
    have hlin : HasDerivAt (fun z : ℂ => z₀ + z) 1 0 := (hasDerivAt_id 0).const_add z₀
    have hg'0 : HasDerivAt (deriv g) (deriv (deriv g) z₀) (z₀ + 0) := by simpa using hg'_at
    simpa using (hg'0.comp 0 hlin).comp_ofReal
  have hg_line2 : HasDerivAt (fun y : ℝ => g (z₀ + Complex.I * (y : ℂ))) (Complex.I * deriv g z₀) 0 := by
    have hlin : HasDerivAt (fun z : ℂ => z₀ + Complex.I * z) Complex.I 0 := by
      simpa using ((hasDerivAt_id 0).const_mul Complex.I).const_add z₀
    have hg0 : HasDerivAt g (deriv g z₀) (z₀ + Complex.I * 0) := by simpa using hg_at
    simpa using (hg0.comp 0 hlin).comp_ofReal.congr_deriv (mul_comm _ _)
  have hg'_line2 : HasDerivAt (fun y : ℝ => Complex.I * deriv g (z₀ + Complex.I * (y : ℂ)))
      (Complex.I * (Complex.I * deriv (deriv g) z₀)) 0 := by
    have hlin : HasDerivAt (fun z : ℂ => z₀ + Complex.I * z) Complex.I 0 := by
      simpa using ((hasDerivAt_id 0).const_mul Complex.I).const_add z₀
    have hg'0 : HasDerivAt (deriv g) (deriv (deriv g) z₀) (z₀ + Complex.I * 0) := by simpa using hg'_at
    have hbase : HasDerivAt (fun y : ℝ => deriv g (z₀ + Complex.I * (y : ℂ)))
        (Complex.I * deriv (deriv g) z₀) 0 := by
      simpa using (hg'0.comp 0 hlin).comp_ofReal.congr_deriv (mul_comm _ _)
    exact hbase.const_mul Complex.I
  have hu₁' : HasDerivAt u₁' (2 * ((deriv g z₀).re * (deriv g z₀).re +
      (g z₀).re * (deriv (deriv g) z₀).re +
      ((deriv g z₀).im * (deriv g z₀).im + (g z₀).im * (deriv (deriv g) z₀).im))) 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg_line1
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg_line1
    have hre' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg'_line1
    have him' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg'_line1
    exact (((hre.mul hre').add (him.mul him')).const_mul 2).congr_deriv (by simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_zero, add_zero])
  have hu₂' : HasDerivAt u₂'
      (2 * ((Complex.I * deriv g z₀).re * (Complex.I * deriv g z₀).re +
        (g z₀).re * (Complex.I * (Complex.I * deriv (deriv g) z₀)).re +
        ((Complex.I * deriv g z₀).im * (Complex.I * deriv g z₀).im +
          (g z₀).im * (Complex.I * (Complex.I * deriv (deriv g) z₀)).im))) 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg_line2
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg_line2
    have hre' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg'_line2
    have him' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg'_line2
    exact (((hre.mul hre').add (him.mul him')).const_mul 2).congr_deriv (by simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_zero, mul_zero, add_zero])
  have hu₁_0 : u₁ 0 = Complex.normSq (g z₀) := by simp [u₁]
  have hu₂_0 : u₂ 0 = Complex.normSq (g z₀) := by simp [u₂]
  have hφ'1 : HasDerivAt (fun x => φ' (u₁ x)) (φ'' (Complex.normSq (g z₀)) * u₁' 0) 0 := by
    have h := (hu₁_0 ▸ hφ').comp 0 hu₁.self_of_nhds; rw [hu₁_0] at h; exact h
  have hφ'2 : HasDerivAt (fun y => φ' (u₂ y)) (φ'' (Complex.normSq (g z₀)) * u₂' 0) 0 := by
    have h := (hu₂_0 ▸ hφ').comp 0 hu₂.self_of_nhds; rw [hu₂_0] at h; exact h
  have hd₁ : HasDerivAt D₁ ((φ'' (Complex.normSq (g z₀)) * u₁' 0) * u₁' 0 +
      φ' (Complex.normSq (g z₀)) * (2 * ((deriv g z₀).re * (deriv g z₀).re +
        (g z₀).re * (deriv (deriv g) z₀).re +
        ((deriv g z₀).im * (deriv g z₀).im + (g z₀).im * (deriv (deriv g) z₀).im)))) 0 :=
    (hφ'1.fun_mul hu₁').congr_deriv (by rw [hu₁_0])
  have hd₂ : HasDerivAt D₂ ((φ'' (Complex.normSq (g z₀)) * u₂' 0) * u₂' 0 +
      φ' (Complex.normSq (g z₀)) *
        (2 * ((Complex.I * deriv g z₀).re * (Complex.I * deriv g z₀).re +
          (g z₀).re * (Complex.I * (Complex.I * deriv (deriv g) z₀)).re +
          ((Complex.I * deriv g z₀).im * (Complex.I * deriv g z₀).im +
            (g z₀).im * (Complex.I * (Complex.I * deriv (deriv g) z₀)).im)))) 0 :=
    (hφ'2.fun_mul hu₂').congr_deriv (by rw [hu₂_0])
  refine ⟨D₁, D₂, _, _, hD₁, hd₁, hD₂, hd₂, ?_⟩
  simp only [u₁', u₂', add_zero, mul_zero, Complex.ofReal_zero]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub]
  ring

/-! ## 2. Explicit negative-curvature metric on `ℂ \ {0, 1}` -/

private noncomputable def Hfun (t : ℝ) : ℝ :=
  32 + Real.log (1 + t) - (1 / 2) * Real.log t

private noncomputable def ρ (w : ℂ) : ℝ :=
  (1 / 16 : ℝ) * Real.sqrt (Real.sqrt (1 + ‖w‖) * Real.sqrt (1 + ‖w - 1‖)) /
    (‖w‖ * Real.sqrt ‖w - 1‖ * Hfun (Complex.normSq w))

private lemma Hfun_ge_32 {t : ℝ} (ht : 0 < t) : 32 ≤ Hfun t := by
  have hsq : 0 ≤ (Real.sqrt t - 1) ^ 2 := sq_nonneg _
  have hsqrt_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hle_sum : 2 * Real.sqrt t ≤ 1 + t := by nlinarith
  have hlog_le : Real.log (2 * Real.sqrt t) ≤ Real.log (1 + t) :=
    Real.log_le_log (by positivity) hle_sum
  rw [Real.log_mul two_ne_zero (Real.sqrt_ne_zero'.mpr ht), Real.log_sqrt ht.le] at hlog_le
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  dsimp [Hfun]
  linarith

private lemma ρ_pos {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) : 0 < ρ w := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hs : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1)
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  have hL : 32 ≤ Hfun (Complex.normSq w) := Hfun_ge_32 hns
  dsimp [ρ]
  positivity

private lemma ρ_continuousOn : ContinuousOn ρ ({0, 1}ᶜ : Set ℂ) := by
  intro w hw
  have hw0 : w ≠ 0 := fun h => hw (by simp [h])
  have hw1 : w ≠ 1 := fun h => hw (by simp [h])
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  have h1ns : 0 < 1 + Complex.normSq w := by linarith
  have hL : Hfun (Complex.normSq w) ≠ 0 := by linarith [Hfun_ge_32 hns]
  have hden : ‖w‖ * Real.sqrt ‖w - 1‖ * Hfun (Complex.normSq w) ≠ 0 := by
    have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hs : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1)
    positivity
  have hc_num : ContinuousAt (fun z : ℂ =>
      (1 / 16 : ℝ) * Real.sqrt (Real.sqrt (1 + ‖z‖) * Real.sqrt (1 + ‖z - 1‖))) w :=
    continuousAt_const.mul ((continuous_const.add continuous_norm).sqrt.mul
      ((continuous_const.add (continuous_id.sub continuous_const).norm).sqrt)).sqrt.continuousAt
  have hc_H : ContinuousAt (fun z : ℂ => Hfun (Complex.normSq z)) w := by
    have hc1 : ContinuousAt (fun z : ℂ => Real.log (1 + Complex.normSq z)) w :=
      ContinuousAt.comp (f := fun z : ℂ => 1 + Complex.normSq z) (Real.continuousAt_log h1ns.ne') (continuousAt_const.add Complex.continuous_normSq.continuousAt)
    have hc2 : ContinuousAt (fun z : ℂ => Real.log (Complex.normSq z)) w :=
      (Real.continuousAt_log hns.ne').comp Complex.continuous_normSq.continuousAt
    exact (continuousAt_const.add hc1).sub (continuousAt_const.mul hc2)
  have hc_den : ContinuousAt (fun z : ℂ => ‖z‖ * Real.sqrt ‖z - 1‖ * Hfun (Complex.normSq z)) w :=
    ((continuous_norm.continuousAt.mul
      ((continuous_id.sub continuous_const).norm.sqrt.continuousAt)).mul hc_H)
  exact (hc_num.div hc_den hden).continuousWithinAt

private lemma hasLaplacianAt_log_one_sub_normSq {z₀ : ℂ} (hz : Complex.normSq z₀ < 1) :
    HasLaplacianAt (fun z => Real.log (1 - Complex.normSq z)) z₀ (-4 / (1 - Complex.normSq z₀) ^ 2) := by
  let φ : ℝ → ℝ := fun t => Real.log (1 - t)
  let φ' : ℝ → ℝ := fun t => -(1 - t)⁻¹
  let φ'' : ℝ → ℝ := fun t => -((1 - t) ^ 2)⁻¹
  have h1t : 0 < 1 - Complex.normSq z₀ := sub_pos.mpr hz
  have hφ : ∀ᶠ t in 𝓝 (Complex.normSq z₀), HasDerivAt φ (φ' t) t := by
    have hnb : ∀ᶠ t in 𝓝 (Complex.normSq z₀), t ∈ Iio (1 : ℝ) := Iio_mem_nhds hz
    refine hnb.mono fun t ht => ?_
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
    exact ((Real.hasDerivAt_log (sub_pos.mpr ht).ne').comp t h1).congr_deriv (by dsimp [φ']; ring)
  have hφ' : HasDerivAt φ' (φ'' (Complex.normSq z₀)) (Complex.normSq z₀) := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) (Complex.normSq z₀) :=
      (hasDerivAt_id _).const_sub 1
    exact ((h1.inv h1t.ne').neg).congr_deriv (by
      dsimp [φ'']; field_simp [h1t.ne'])
  have hbase := HasLaplacianAt.comp_normSq (g := fun z : ℂ => z) (s := Set.univ)
    differentiableOn_id isOpen_univ (Set.mem_univ z₀) hφ hφ'
  have hderiv : deriv (fun z : ℂ => z) z₀ = 1 := congrFun deriv_id'' z₀
  have hval : 4 * Complex.normSq (deriv (fun z : ℂ => z) z₀) *
      (Complex.normSq z₀ * φ'' (Complex.normSq z₀) + φ' (Complex.normSq z₀)) =
      -4 / (1 - Complex.normSq z₀) ^ 2 := by
    rw [hderiv, Complex.normSq_one]
    dsimp [φ', φ'']
    field_simp [h1t.ne']
    ring
  rw [hval] at hbase; exact hbase

private lemma hasLaplacianAt_log_normSq {g : ℂ → ℂ} {s : Set ℂ} {z₀ : ℂ}
    (hg : DifferentiableOn ℂ g s) (hs : IsOpen s) (hz : z₀ ∈ s) (hg0 : g z₀ ≠ 0) :
    HasLaplacianAt (fun z => Real.log (Complex.normSq (g z))) z₀ 0 := by
  let φ : ℝ → ℝ := Real.log
  let φ' : ℝ → ℝ := fun t => t⁻¹
  let φ'' : ℝ → ℝ := fun t => -(t ^ 2)⁻¹
  have ht0 : 0 < Complex.normSq (g z₀) := Complex.normSq_pos.mpr hg0
  have hnb : ∀ᶠ t in 𝓝 (Complex.normSq (g z₀)), t ∈ Ioi (0 : ℝ) := Ioi_mem_nhds ht0
  have hφ : ∀ᶠ t in 𝓝 (Complex.normSq (g z₀)), HasDerivAt φ (φ' t) t :=
    hnb.mono fun t ht => Real.hasDerivAt_log ht.ne'
  have hφ' : HasDerivAt φ' (φ'' (Complex.normSq (g z₀))) (Complex.normSq (g z₀)) :=
    ((hasDerivAt_id (Complex.normSq (g z₀))).inv ht0.ne').congr_deriv (by
      dsimp [φ'']; field_simp [ht0.ne'])
  have hbase := HasLaplacianAt.comp_normSq hg hs hz hφ hφ'
  have hval : 4 * Complex.normSq (deriv g z₀) *
      (Complex.normSq (g z₀) * φ'' (Complex.normSq (g z₀)) + φ' (Complex.normSq (g z₀))) = 0 := by
    dsimp [φ', φ'']
    field_simp [ht0.ne']
    ring
  simpa [φ, hval] using hbase

private lemma hasLaplacianAt_log_one_add_norm {g : ℂ → ℂ} {s : Set ℂ} {z₀ : ℂ}
    (hg : DifferentiableOn ℂ g s) (hs : IsOpen s) (hz : z₀ ∈ s) (hg0 : g z₀ ≠ 0) :
    HasLaplacianAt (fun z => Real.log (1 + ‖g z‖)) z₀
      (Complex.normSq (deriv g z₀) / (‖g z₀‖ * (1 + ‖g z₀‖) ^ 2)) := by
  let φ : ℝ → ℝ := fun t => Real.log (1 + Real.sqrt t)
  let φ' : ℝ → ℝ := fun t => 1 / (2 * Real.sqrt t * (1 + Real.sqrt t))
  let φ'' : ℝ → ℝ := fun t => -(1 + 2 * Real.sqrt t) / (4 * t * Real.sqrt t * (1 + Real.sqrt t) ^ 2)
  have ht0 : 0 < Complex.normSq (g z₀) := Complex.normSq_pos.mpr hg0
  have hr0 : 0 < ‖g z₀‖ := norm_pos_iff.mpr hg0
  have hnb : ∀ᶠ t in 𝓝 (Complex.normSq (g z₀)), t ∈ Ioi (0 : ℝ) := Ioi_mem_nhds ht0
  have hφ : ∀ᶠ t in 𝓝 (Complex.normSq (g z₀)), HasDerivAt φ (φ' t) t := by
    refine hnb.mono fun t ht => ?_
    have hs1 : HasDerivAt (fun x : ℝ => 1 + Real.sqrt x) (1 / (2 * Real.sqrt t)) t :=
      (Real.hasDerivAt_sqrt ht.ne').const_add 1
    have hpos : 0 < 1 + Real.sqrt t := by positivity
    have hlog := (Real.hasDerivAt_log hpos.ne').comp t hs1
    refine hlog.congr_deriv ?_
    dsimp [φ']
    field_simp [hpos.ne', (Real.sqrt_pos.mpr ht).ne']
  have hφ' : HasDerivAt φ' (φ'' (Complex.normSq (g z₀))) (Complex.normSq (g z₀)) := by
    have hden_d : HasDerivAt (fun t : ℝ => 2 * Real.sqrt t * (1 + Real.sqrt t))
        (2 * (1 / (2 * Real.sqrt (Complex.normSq (g z₀)))) * (1 + Real.sqrt (Complex.normSq (g z₀))) +
          2 * Real.sqrt (Complex.normSq (g z₀)) * (1 / (2 * Real.sqrt (Complex.normSq (g z₀)))))
        (Complex.normSq (g z₀)) := by
      have hs1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (Complex.normSq (g z₀))))
          (Complex.normSq (g z₀)) := Real.hasDerivAt_sqrt ht0.ne'
      exact (hs1.const_mul 2).fun_mul (hs1.const_add 1)
    have hden0 : 2 * Real.sqrt (Complex.normSq (g z₀)) * (1 + Real.sqrt (Complex.normSq (g z₀))) ≠ 0 := by positivity
    have hinv : HasDerivAt (fun t : ℝ => (2 * Real.sqrt t * (1 + Real.sqrt t))⁻¹) (φ'' (Complex.normSq (g z₀))) (Complex.normSq (g z₀)) :=
      (hden_d.inv hden0).congr_deriv ?_
    · exact hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by dsimp [φ']; rw [one_div])
    · dsimp [φ'']
      have hsq : Real.sqrt (Complex.normSq (g z₀)) ^ 2 = Complex.normSq (g z₀) :=
        Real.sq_sqrt ht0.le
      have hsr_ne : Real.sqrt (Complex.normSq (g z₀)) ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      field_simp [hsr_ne, ht0.ne']
      rw [hsq]
      ring
  have hbase := HasLaplacianAt.comp_normSq hg hs hz hφ hφ'
  have hsr : Real.sqrt (Complex.normSq (g z₀)) = ‖g z₀‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq hr0.le]
  have heq : ∀ z : ℂ, Real.log (1 + ‖g z‖) = φ (Complex.normSq (g z)) := fun z => by
    dsimp [φ]; rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hval : 4 * Complex.normSq (deriv g z₀) *
      (Complex.normSq (g z₀) * φ'' (Complex.normSq (g z₀)) + φ' (Complex.normSq (g z₀))) =
      Complex.normSq (deriv g z₀) / (‖g z₀‖ * (1 + ‖g z₀‖) ^ 2) := by
    dsimp [φ', φ'']
    rw [hsr, Complex.normSq_eq_norm_sq]
    field_simp [hr0.ne']
    ring
  rw [show (fun z => Real.log (1 + ‖g z‖)) = fun z => φ (Complex.normSq (g z)) from funext heq]
  simpa [hval] using hbase

private lemma hasLaplacianAt_neg_log_Hfun {g : ℂ → ℂ} {s : Set ℂ} {z₀ : ℂ}
    (hg : DifferentiableOn ℂ g s) (hs : IsOpen s) (hz : z₀ ∈ s) (hg0 : g z₀ ≠ 0) :
    HasLaplacianAt (fun z => -Real.log (Hfun (Complex.normSq (g z)))) z₀
      (Complex.normSq (deriv g z₀) *
        ((Complex.normSq (g z₀) - 1) ^ 2 /
            (Complex.normSq (g z₀) * (1 + Complex.normSq (g z₀)) ^ 2 *
              (Hfun (Complex.normSq (g z₀))) ^ 2) -
          4 / ((1 + Complex.normSq (g z₀)) ^ 2 * Hfun (Complex.normSq (g z₀))))) := by
  let t₀ : ℝ := Complex.normSq (g z₀)
  have ht0 : 0 < t₀ := Complex.normSq_pos.mpr hg0
  let φ : ℝ → ℝ := fun t => -Real.log (Hfun t)
  let H' : ℝ → ℝ := fun t => (t - 1) / (2 * t * (1 + t))
  let H'' : ℝ → ℝ := fun t => (1 + 2 * t - t ^ 2) / (2 * t ^ 2 * (1 + t) ^ 2)
  let φ' : ℝ → ℝ := fun t => -(H' t / Hfun t)
  let φ'' : ℝ → ℝ := fun t => (H' t ^ 2 - H'' t * Hfun t) / Hfun t ^ 2
  have hH_deriv : ∀ t : ℝ, 0 < t → HasDerivAt Hfun (H' t) t := fun t ht => by
    have h1t : 1 + t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + t)⁻¹ t := by
      exact ((Real.hasDerivAt_log h1t).comp t ((hasDerivAt_id t).const_add 1)).congr_deriv (mul_one _)
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
    have hH : HasDerivAt Hfun ((1 + t)⁻¹ - (1 / 2) * t⁻¹) t :=
      ((h1.const_add 32).sub (h2.const_mul (1 / 2)))
    refine hH.congr_deriv ?_
    dsimp [H']
    field_simp [ht.ne', h1t]
    ring
  have hnb : ∀ᶠ t in 𝓝 t₀, t ∈ Ioi (0 : ℝ) := Ioi_mem_nhds ht0
  have hφ : ∀ᶠ t in 𝓝 t₀, HasDerivAt φ (φ' t) t := by
    refine hnb.mono fun t ht => ?_
    have hH0 : Hfun t ≠ 0 := by linarith [Hfun_ge_32 ht]
    have hlog := (Real.hasDerivAt_log hH0).comp t (hH_deriv t ht)
    exact (hlog.neg).congr_deriv (by dsimp [φ']; ring)
  have hφ' : HasDerivAt φ' (φ'' t₀) t₀ := by
    have h1t₀ : 1 + t₀ ≠ 0 := by linarith
    have hH'0 : HasDerivAt H' (H'' t₀) t₀ := by
      have hnum : HasDerivAt (fun x : ℝ => x - 1) 1 t₀ := (hasDerivAt_id t₀).sub_const 1
      have hden : HasDerivAt (fun x : ℝ => 2 * x * (1 + x)) (2 * (1 + t₀) + 2 * t₀ * 1) t₀ :=
        (((hasDerivAt_id t₀).const_mul 2).congr_deriv (mul_one 2)).fun_mul ((hasDerivAt_id t₀).const_add 1)
      have hden0 : 2 * t₀ * (1 + t₀) ≠ 0 := by positivity
      have hq := (hnum.div hden hden0)
      refine hq.congr_deriv ?_
      dsimp [H'']
      field_simp [ht0.ne', h1t₀]
      ring
    have hH0 : Hfun t₀ ≠ 0 := by linarith [Hfun_ge_32 ht0]
    have hq := (hH'0.div (hH_deriv t₀ ht0) hH0).neg
    refine hq.congr_deriv ?_
    dsimp [φ'']
    field_simp [hH0]
    ring
  have hbase := HasLaplacianAt.comp_normSq hg hs hz hφ hφ'
  have hval : 4 * Complex.normSq (deriv g z₀) * (t₀ * φ'' t₀ + φ' t₀) =
      Complex.normSq (deriv g z₀) *
        ((t₀ - 1) ^ 2 / (t₀ * (1 + t₀) ^ 2 * Hfun t₀ ^ 2) -
          4 / ((1 + t₀) ^ 2 * Hfun t₀)) := by
    dsimp [φ', φ'', H', H'']
    have hH0 : Hfun t₀ ≠ 0 := by linarith [Hfun_ge_32 ht0]
    field_simp [ht0.ne', (by linarith : 1 + t₀ ≠ 0), hH0]
    ring
  simpa [φ, t₀, hval] using hbase

private lemma curvature_ineq_case3 {r s L : ℝ} (hr : 0 < r) (hs : 1 / 2 < s) (hL : 32 ≤ L)
    (h_rs : r ≤ 1 + s) (hr_out : r < 1 / 2 ∨ 2 < r) :
    (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) / (r ^ 2 * s * L ^ 2) ≤
      (r ^ 2 - 1) ^ 2 / (r ^ 2 * (1 + r ^ 2) ^ 2 * L ^ 2) := by
  have h_sq_cmp : 9 * (1 + r ^ 2) ^ 2 ≤ 25 * (r ^ 2 - 1) ^ 2 := by
    have h_abs : 3 * (1 + r ^ 2) ≤ 5 * |r ^ 2 - 1| := by
      rcases hr_out with hr_lo | hr_hi
      · rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    calc
      9 * (1 + r ^ 2) ^ 2 = (3 * (1 + r ^ 2)) ^ 2 := by ring
      _ ≤ (5 * |r ^ 2 - 1|) ^ 2 := pow_le_pow_left₀ (by positivity) h_abs 2
      _ = 25 * (r ^ 2 - 1) ^ 2 := by rw [mul_pow, sq_abs]; ring
  have h_sqrt_le : Real.sqrt ((1 + r) * (1 + s)) ≤ 4 * s := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1r : 1 + r ≤ 5 * s := by linarith
    have h1s : 1 + s ≤ 3 * s := by linarith
    have hmul := mul_le_mul h1r h1s (by positivity) (by positivity)
    nlinarith
  have hL_pos : 0 < L := by linarith
  have hden1 : 0 < r ^ 2 * s * L ^ 2 := by positivity
  have hden2 : 0 < r ^ 2 * (1 + r ^ 2) ^ 2 * L ^ 2 := by positivity
  have hmul : (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) ≤ (1 / 64 : ℝ) * s := by linarith
  have h1 : (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) * (r ^ 2 * (1 + r ^ 2) ^ 2 * L ^ 2) ≤
      (1 / 64 : ℝ) * s * (r ^ 2 * (1 + r ^ 2) ^ 2 * L ^ 2) :=
    mul_le_mul_of_nonneg_right hmul hden2.le
  have hcoef : (1 / 64 : ℝ) * (1 + r ^ 2) ^ 2 ≤ (r ^ 2 - 1) ^ 2 := by nlinarith [sq_nonneg (1 + r ^ 2)]
  have h2 : (1 / 64 : ℝ) * (1 + r ^ 2) ^ 2 * (r ^ 2 * s * L ^ 2) ≤
      (r ^ 2 - 1) ^ 2 * (r ^ 2 * s * L ^ 2) :=
    mul_le_mul_of_nonneg_right hcoef hden1.le
  have h3 : (1 / 64 : ℝ) * s * (r ^ 2 * (1 + r ^ 2) ^ 2 * L ^ 2) =
      (1 / 64 : ℝ) * (1 + r ^ 2) ^ 2 * (r ^ 2 * s * L ^ 2) := by ring
  exact (div_le_div_iff₀ hden1 hden2).mpr (h1.trans (h3.trans_le h2))

private lemma curvature_ineq {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    (ρ w) ^ 2 ≤
      (Complex.normSq w - 1) ^ 2 /
          (Complex.normSq w * (1 + Complex.normSq w) ^ 2 * (Hfun (Complex.normSq w)) ^ 2) -
        4 / ((1 + Complex.normSq w) ^ 2 * Hfun (Complex.normSq w)) +
      1 / (4 * ‖w‖ * (1 + ‖w‖) ^ 2) +
      1 / (4 * ‖w - 1‖ * (1 + ‖w - 1‖) ^ 2) := by
  set r : ℝ := ‖w‖
  set s : ℝ := ‖w - 1‖
  set L : ℝ := Hfun (Complex.normSq w)
  have hr : 0 < r := norm_pos_iff.mpr hw0
  have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hw1)
  have hns : Complex.normSq w = r ^ 2 := Complex.normSq_eq_norm_sq w
  have hL : 32 ≤ L := Hfun_ge_32 (Complex.normSq_pos.mpr hw0)
  have h_mid : 4 / ((1 + r ^ 2) ^ 2 * L) ≤ 1 / (8 * r * (1 + r) ^ 2) := by
    have h2r : 2 * r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
    have h1r : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
    have hden_le : 32 * r * (1 + r) ^ 2 ≤ (1 + r ^ 2) ^ 2 * L := calc
      32 * r * (1 + r) ^ 2 = 16 * (2 * r) * (1 + r) ^ 2 := by ring
      _ ≤ 16 * (1 + r ^ 2) * (2 * (1 + r ^ 2)) := by
        gcongr
      _ = 32 * (1 + r ^ 2) ^ 2 := by ring
      _ ≤ L * (1 + r ^ 2) ^ 2 := by gcongr
      _ = (1 + r ^ 2) ^ 2 * L := by ring
    have hnum_le : 4 * (8 * r * (1 + r) ^ 2) ≤ 1 * ((1 + r ^ 2) ^ 2 * L) := by linarith
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hnum_le
  have h_red : (ρ w) ^ 2 ≤
      (r ^ 2 - 1) ^ 2 / (r ^ 2 * (1 + r ^ 2) ^ 2 * L ^ 2) +
      1 / (8 * r * (1 + r) ^ 2) + 1 / (4 * s * (1 + s) ^ 2) →
      (ρ w) ^ 2 ≤
        (Complex.normSq w - 1) ^ 2 /
            (Complex.normSq w * (1 + Complex.normSq w) ^ 2 * L ^ 2) -
          4 / ((1 + Complex.normSq w) ^ 2 * L) +
        1 / (4 * r * (1 + r) ^ 2) + 1 / (4 * s * (1 + s) ^ 2) := by
    intro h
    rw [hns]
    have h14 : 1 / (4 * r * (1 + r) ^ 2) = 1 / (8 * r * (1 + r) ^ 2) + 1 / (8 * r * (1 + r) ^ 2) := by
      field_simp; ring
    linarith [h, h_mid, h14]
  apply h_red
  have hρ_sq : (ρ w) ^ 2 =
      (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) / (r ^ 2 * s * L ^ 2) := by
    have hρ_eq : ρ w = (1 / 16 : ℝ) * Real.sqrt (Real.sqrt (1 + r) * Real.sqrt (1 + s)) / (r * Real.sqrt s * L) := rfl
    rw [hρ_eq]
    rw [div_pow, mul_pow, mul_pow, mul_pow]
    have hprod_sqrt : Real.sqrt (Real.sqrt (1 + r) * Real.sqrt (1 + s)) ^ 2 =
        Real.sqrt ((1 + r) * (1 + s)) := by
      rw [Real.sq_sqrt (by positivity), Real.sqrt_mul (by positivity)]
    rw [hprod_sqrt, Real.sq_sqrt hs.le]
    ring
  rw [hρ_sq]
  have hsr_nn : 0 ≤ Real.sqrt ((1 + r) * (1 + s)) := Real.sqrt_nonneg _
  have ht1_nn : 0 ≤ (r ^ 2 - 1) ^ 2 / (r ^ 2 * (1 + r ^ 2) ^ 2 * L ^ 2) := by positivity
  have ht2_nn : 0 ≤ 1 / (8 * r * (1 + r) ^ 2) := by positivity
  have ht3_nn : 0 ≤ 1 / (4 * s * (1 + s) ^ 2) := by positivity
  by_cases hs12 : s ≤ 1 / 2
  · have hr_lb : 1 / 2 ≤ r := by
      have h1 : ‖(1 : ℂ)‖ - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := norm_sub_norm_le 1 w
      have h2 : ‖(1 : ℂ) - w‖ = s := by rw [norm_sub_rev]
      rw [norm_one, h2] at h1
      linarith
    have hr_ub : r ≤ 3 / 2 := by
      have h1 : ‖w‖ - ‖(1 : ℂ)‖ ≤ ‖w - 1‖ := norm_sub_norm_le w 1
      rw [norm_one] at h1
      linarith
    have h_sqrt_le : Real.sqrt ((1 + r) * (1 + s)) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith
    have hr_sq : 1 / 4 ≤ r ^ 2 := by nlinarith
    have hL_sq : 1024 ≤ L ^ 2 := by nlinarith
    have hrL : 256 ≤ r ^ 2 * L ^ 2 := by nlinarith [mul_le_mul hr_sq hL_sq (by norm_num) (by positivity)]
    have hs1 : 4 * (1 + s) ^ 2 ≤ 9 := by nlinarith
    have h_cmp : (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) / (r ^ 2 * s * L ^ 2) ≤
        1 / (4 * s * (1 + s) ^ 2) := by
      have h1 : (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) ≤ 1 / 128 := by linarith
      have h2 : (1 / 128 : ℝ) * (4 * s * (1 + s) ^ 2) ≤ (9 / 128 : ℝ) * s := by
        have := mul_le_mul_of_nonneg_left hs1 hs.le
        linarith
      have h3 : (9 / 128 : ℝ) * s ≤ 256 * s := by linarith
      have h4 : 256 * s ≤ r ^ 2 * s * L ^ 2 := by
        calc
          256 * s ≤ (r ^ 2 * L ^ 2) * s := mul_le_mul_of_nonneg_right hrL hs.le
          _ = r ^ 2 * s * L ^ 2 := by ring
      have hden_mul : (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) * (4 * s * (1 + s) ^ 2) ≤
          1 * (r ^ 2 * s * L ^ 2) := by
        have ha : (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) * (4 * s * (1 + s) ^ 2) ≤
            (1 / 128 : ℝ) * (4 * s * (1 + s) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        linarith
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hden_mul
    linarith
  · push Not at hs12
    by_cases hr_mid : 1 / 2 ≤ r ∧ r ≤ 2
    · have hs_ub : s ≤ 3 := by
        have h1 : ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le w 1
        rw [norm_one] at h1
        linarith [hr_mid.2]
      have h_sqrt_le : Real.sqrt ((1 + r) * (1 + s)) ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]
        nlinarith [hr_mid.2]
      have hr_sq : 1 / 4 ≤ r ^ 2 := by nlinarith [hr_mid.1]
      have hr2s : 1 / 8 ≤ r ^ 2 * s := by nlinarith [hr_sq, hs12]
      have hL_sq : 1024 ≤ L ^ 2 := by nlinarith
      have hden_le : 128 ≤ r ^ 2 * s * L ^ 2 := by
        have := mul_le_mul hr2s hL_sq (by norm_num) (by positivity)
        linarith
      have hr_den : 8 * r * (1 + r) ^ 2 ≤ 144 := by
        have h1 : (1 + r) ^ 2 ≤ 9 := by nlinarith [hr_mid.2]
        have h2 : 8 * r ≤ 16 := by linarith [hr_mid.2]
        exact (mul_le_mul h2 h1 (by positivity) (by norm_num)).trans_eq (by norm_num)
      have h_cmp : (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) / (r ^ 2 * s * L ^ 2) ≤
          1 / (8 * r * (1 + r) ^ 2) := by
        have ha : (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) * (8 * r * (1 + r) ^ 2) ≤
            (1 / 64 : ℝ) * 144 := by
          have hb : (1 / 256 : ℝ) * Real.sqrt ((1 + r) * (1 + s)) ≤ 1 / 64 := by linarith
          exact mul_le_mul hb hr_den (by positivity) (by norm_num)
        exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      linarith
    · have hr_out : r < 1 / 2 ∨ 2 < r := by
        by_contra hno; push Not at hno; exact hr_mid ⟨hno.1, hno.2⟩
      have h_rs : r ≤ 1 + s := by
        have h1 : ‖w‖ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (w - 1) 1
        simpa [r, s, norm_one, add_comm] using h1
      have h_cmp := curvature_ineq_case3 hr hs12 hL h_rs hr_out
      linarith only [h_cmp, ht2_nn, ht3_nn]

private lemma ρ_lower_bound {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    (1 / 16 : ℝ) / (‖w‖ * Hfun (Complex.normSq w)) ≤ ρ w := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hs : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1)
  have hL : 0 < Hfun (Complex.normSq w) := by linarith [Hfun_ge_32 (Complex.normSq_pos.mpr hw0)]
  have hs1 : ‖w - 1‖ ≤ 1 + ‖w‖ := by
    have := norm_sub_le w 1
    simpa [norm_one, add_comm] using this
  have hs2 : ‖w - 1‖ ≤ 1 + ‖w - 1‖ := by linarith
  have hsq : Real.sqrt ‖w - 1‖ ≤ Real.sqrt (Real.sqrt (1 + ‖w‖) * Real.sqrt (1 + ‖w - 1‖)) := by
    refine Real.sqrt_le_sqrt ?_
    calc
      ‖w - 1‖ = Real.sqrt ‖w - 1‖ * Real.sqrt ‖w - 1‖ := (Real.mul_self_sqrt hs.le).symm
      _ ≤ Real.sqrt (1 + ‖w‖) * Real.sqrt (1 + ‖w - 1‖) :=
        mul_le_mul (Real.sqrt_le_sqrt hs1) (Real.sqrt_le_sqrt hs2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  dsimp [ρ]
  have hnum : (1 / 16 : ℝ) * Real.sqrt ‖w - 1‖ ≤
      (1 / 16 : ℝ) * Real.sqrt (Real.sqrt (1 + ‖w‖) * Real.sqrt (1 + ‖w - 1‖)) := by gcongr
  calc
    (1 / 16 : ℝ) / (‖w‖ * Hfun (Complex.normSq w)) =
        (1 / 16 : ℝ) * Real.sqrt ‖w - 1‖ / (‖w‖ * Real.sqrt ‖w - 1‖ * Hfun (Complex.normSq w)) := by
      have hsr : Real.sqrt ‖w - 1‖ ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      field_simp [hsr, hr.ne', hL.ne']
    _ ≤ (1 / 16 : ℝ) * Real.sqrt (Real.sqrt (1 + ‖w‖) * Real.sqrt (1 + ‖w - 1‖)) /
        (‖w‖ * Real.sqrt ‖w - 1‖ * Hfun (Complex.normSq w)) := by
      gcongr

/-! ## 3. Ahlfors–Schwarz lemma on `ball 0 2` → `ball 0 1` -/

private lemma ahlfors_schwarz_disk {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2))
    (h01 : ∀ z ∈ ball 0 2, f z ≠ 0 ∧ f z ≠ 1) :
    ∀ z ∈ ball 0 1, ρ (f z) * ‖deriv f z‖ ≤ 2 / (1 - Complex.normSq z) := by
  let Q : ℂ → ℝ := fun z => (1 - Complex.normSq z) * ρ (f z) * ‖deriv f z‖ / 2
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 2 := fun z hz => by
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    linarith
  have hQ_cont : ContinuousOn Q (closedBall 0 1) := by
    have hf_cont : ContinuousOn f (closedBall 0 1) := hf.continuousOn.mono hsub
    have hf'_cont : ContinuousOn (deriv f) (closedBall 0 1) :=
      (hf.deriv isOpen_ball).continuousOn.mono hsub
    have hρ_cont : ContinuousOn (fun z => ρ (f z)) (closedBall 0 1) :=
      ρ_continuousOn.comp hf_cont fun z hz => by
        have h := h01 z (hsub hz)
        simp [h.1, h.2]
    refine (((continuous_const.sub Complex.continuous_normSq).continuousOn.mul hρ_cont).mul
      hf'_cont.norm).div_const 2
  have hne : (closedBall (0 : ℂ) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn hne hQ_cont
  have hz₀_le1 : ∀ z ∈ ball 0 1, Q z ≤ 1 := fun z hz => by
    by_cases hQ : Q z₀ ≤ 1
    · exact (hz₀_max (ball_subset_closedBall hz)).trans hQ
    · exfalso
      push Not at hQ
      have hns_lt : Complex.normSq z₀ < 1 := by
        by_contra hge
        push Not at hge
        have hbd : ‖z₀‖ = 1 := by
          have hle1 : ‖z₀‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz₀_mem
          have h1ns : 1 ≤ ‖z₀‖ ^ 2 := by simpa [Complex.normSq_eq_norm_sq] using hge
          nlinarith [norm_nonneg z₀]
        have hns1 : Complex.normSq z₀ = 1 := by rw [Complex.normSq_eq_norm_sq, hbd, one_pow]
        have hQ0 : Q z₀ = 0 := by simp [Q, hns1]
        linarith
      have hz₀_ball1 : z₀ ∈ ball 0 1 := by
        rw [mem_ball, dist_zero_right]
        have : ‖z₀‖ ^ 2 < 1 := by simpa [Complex.normSq_eq_norm_sq] using hns_lt
        nlinarith [norm_nonneg z₀]
      have hz₀_ball2 : z₀ ∈ ball 0 2 := hsub hz₀_mem
      have hQ_pos : 0 < Q z₀ := by linarith
      have hf'_ne : deriv f z₀ ≠ 0 := by
        intro h0
        have hQ0 : Q z₀ = 0 := by simp [Q, h0]
        linarith
      have h_nhds : closedBall (0 : ℂ) 1 ∈ 𝓝 z₀ :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hz₀_ball1) ball_subset_closedBall
      have hloc_max_Q : IsLocalMax Q z₀ := hz₀_max.isLocalMax h_nhds
      have hQ_contAt : ContinuousAt Q z₀ := hQ_cont.continuousAt h_nhds
      have hQ_pos_nb : ∀ᶠ z in 𝓝 z₀, 0 < Q z := hQ_contAt.eventually (lt_mem_nhds hQ_pos)
      let F : ℂ → ℝ := fun z => Real.log (Q z)
      have hF_max : IsLocalMax F z₀ := by
        have : ∀ᶠ z in 𝓝 z₀, Q z ≤ Q z₀ ∧ 0 < Q z := hloc_max_Q.and hQ_pos_nb
        refine this.mono fun z hz => Real.log_le_log hz.2 hz.1
      have hf0 : f z₀ ≠ 0 := (h01 z₀ hz₀_ball2).1
      have hf1 : f z₀ ≠ 1 := (h01 z₀ hz₀_ball2).2
      have hsub1 : f z₀ - 1 ≠ 0 := sub_ne_zero.mpr hf1
      have hf1_diff : DifferentiableOn ℂ (fun z => f z - 1) (ball 0 2) := hf.sub_const 1
      have hderiv_sub' : deriv (fun z => f z - 1) z₀ = deriv f z₀ := by
        simp [deriv_sub_const]
      have hL1 := hasLaplacianAt_log_one_sub_normSq hns_lt
      have hL2 := (hasLaplacianAt_log_normSq (hf.deriv isOpen_ball) isOpen_ball hz₀_ball2 hf'_ne).const_mul (1 / 2)
      have hL3 := (hasLaplacianAt_log_normSq hf isOpen_ball hz₀_ball2 hf0).const_mul (-(1 / 2))
      have hL4 := (hasLaplacianAt_log_normSq hf1_diff isOpen_ball hz₀_ball2 hsub1).const_mul (-(1 / 4))
      have hL5 := hasLaplacianAt_neg_log_Hfun hf isOpen_ball hz₀_ball2 hf0
      have hL6 := (hasLaplacianAt_log_one_add_norm hf isOpen_ball hz₀_ball2 hf0).const_mul (1 / 4)
      have hL7 := (hasLaplacianAt_log_one_add_norm hf1_diff isOpen_ball hz₀_ball2 hsub1).const_mul (1 / 4)
      have hL0 := HasLaplacianAt.const (Real.log (1 / 32)) z₀
      let G : ℂ → ℝ := fun z =>
        Real.log (1 / 32) + Real.log (1 - Complex.normSq z) +
        (1 / 2) * Real.log (Complex.normSq (deriv f z)) +
        (-(1 / 2)) * Real.log (Complex.normSq (f z)) +
        (-(1 / 4)) * Real.log (Complex.normSq (f z - 1)) +
        (-Real.log (Hfun (Complex.normSq (f z)))) +
        (1 / 4) * Real.log (1 + ‖f z‖) +
        (1 / 4) * Real.log (1 + ‖f z - 1‖)
      have h_sum := ((((((hL0.add hL1).add hL2).add hL3).add hL4).add hL5).add hL6).add hL7
      have hLG : HasLaplacianAt G z₀
          (-4 / (1 - Complex.normSq z₀) ^ 2 +
            Complex.normSq (deriv f z₀) *
              ((Complex.normSq (f z₀) - 1) ^ 2 /
                  (Complex.normSq (f z₀) * (1 + Complex.normSq (f z₀)) ^ 2 *
                    (Hfun (Complex.normSq (f z₀))) ^ 2) -
                4 / ((1 + Complex.normSq (f z₀)) ^ 2 * Hfun (Complex.normSq (f z₀))) +
                1 / (4 * ‖f z₀‖ * (1 + ‖f z₀‖) ^ 2) +
                1 / (4 * ‖f z₀ - 1‖ * (1 + ‖f z₀ - 1‖) ^ 2))) := by
        convert h_sum using 1
        rw [hderiv_sub']
        field_simp
        ring
      have hnb_z₀ : ∀ᶠ z in 𝓝 z₀, F z = G z := by
        have hnb1 : ∀ᶠ z in 𝓝 z₀, z ∈ ball 0 1 := isOpen_ball.mem_nhds hz₀_ball1
        have hnb2 : ∀ᶠ z in 𝓝 z₀, deriv f z ≠ 0 :=
          ((hf.deriv isOpen_ball).continuousOn.continuousAt
            (isOpen_ball.mem_nhds hz₀_ball2)).eventually_ne hf'_ne
        refine (hnb1.and (hQ_pos_nb.and hnb2)).mono fun z hz => ?_
        have hzb1 : z ∈ ball 0 1 := hz.1
        have hzb2 : z ∈ ball 0 2 := hsub (ball_subset_closedBall hzb1)
        have hQz_pos : 0 < Q z := hz.2.1
        have hf'z_ne : deriv f z ≠ 0 := hz.2.2
        have hfz0 : f z ≠ 0 := (h01 z hzb2).1
        have hfz1 : f z ≠ 1 := (h01 z hzb2).2
        have hnsz_lt : 0 < 1 - Complex.normSq z := by
          have : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hzb1
          rw [Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg z]
        have h_1r : 0 < 1 + ‖f z‖ := by positivity
        have h_1s : 0 < 1 + ‖f z - 1‖ := by positivity
        have hHz : 0 < Hfun (Complex.normSq (f z)) := by
          linarith [Hfun_ge_32 (Complex.normSq_pos.mpr hfz0)]
        have hr_pos : 0 < ‖f z‖ := norm_pos_iff.mpr hfz0
        have hs_pos : 0 < ‖f z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hfz1)
        have hd_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr hf'z_ne
        have hQ_eq : Q z = (1 / 32 : ℝ) * (1 - Complex.normSq z) * ‖deriv f z‖ *
            Real.sqrt (Real.sqrt (1 + ‖f z‖) * Real.sqrt (1 + ‖f z - 1‖)) /
            (‖f z‖ * Real.sqrt ‖f z - 1‖ * Hfun (Complex.normSq (f z))) := by
          dsimp [Q, ρ]
          ring
        dsimp [F, G]
        rw [hQ_eq, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hd_pos.ne',
          Real.log_mul (by positivity) hnsz_lt.ne',
          Real.log_sqrt (by positivity),
          Real.log_mul (Real.sqrt_pos.mpr h_1r).ne' (Real.sqrt_pos.mpr h_1s).ne',
          Real.log_sqrt h_1r.le, Real.log_sqrt h_1s.le,
          Real.log_mul (by positivity) hHz.ne',
          Real.log_mul hr_pos.ne' (Real.sqrt_pos.mpr hs_pos).ne',
          Real.log_sqrt hs_pos.le]
        have hns_d : Real.log (Complex.normSq (deriv f z)) = 2 * Real.log ‖deriv f z‖ := by
          rw [Complex.normSq_eq_norm_sq, Real.log_pow]; ring
        have hns_f : Real.log (Complex.normSq (f z)) = 2 * Real.log ‖f z‖ := by
          rw [Complex.normSq_eq_norm_sq, Real.log_pow]; ring
        have hns_f1 : Real.log (Complex.normSq (f z - 1)) = 2 * Real.log ‖f z - 1‖ := by
          rw [Complex.normSq_eq_norm_sq, Real.log_pow]; ring
        rw [hns_d, hns_f, hns_f1]
        ring
      have hLF : HasLaplacianAt F z₀ _ := hLG.congr_of_eventuallyEq hnb_z₀
      have h_nonpos := hLF.nonpos_of_isLocalMax hF_max
      have hcurv := curvature_ineq hf0 hf1
      have h_mul_curv : Complex.normSq (deriv f z₀) * (ρ (f z₀)) ^ 2 ≤
          Complex.normSq (deriv f z₀) *
            ((Complex.normSq (f z₀) - 1) ^ 2 /
                (Complex.normSq (f z₀) * (1 + Complex.normSq (f z₀)) ^ 2 *
                  (Hfun (Complex.normSq (f z₀))) ^ 2) -
              4 / ((1 + Complex.normSq (f z₀)) ^ 2 * Hfun (Complex.normSq (f z₀))) +
              1 / (4 * ‖f z₀‖ * (1 + ‖f z₀‖) ^ 2) +
              1 / (4 * ‖f z₀ - 1‖ * (1 + ‖f z₀ - 1‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcurv (Complex.normSq_nonneg _)
      have h4Q : 4 * (Q z₀) ^ 2 / (1 - Complex.normSq z₀) ^ 2 =
          Complex.normSq (deriv f z₀) * (ρ (f z₀)) ^ 2 := by
        dsimp [Q]
        simp only [Complex.normSq_eq_norm_sq]
        have h1z : 1 - ‖z₀‖ ^ 2 ≠ 0 := by
          rw [← Complex.normSq_eq_norm_sq]; exact (sub_pos.mpr hns_lt).ne'
        field_simp [h1z]
        ring
      have hsplit : 4 / (1 - Complex.normSq z₀) ^ 2 * ((Q z₀) ^ 2 - 1) =
          4 * (Q z₀) ^ 2 / (1 - Complex.normSq z₀) ^ 2 + -4 / (1 - Complex.normSq z₀) ^ 2 := by ring
      have hpos_final : 0 < 4 / (1 - Complex.normSq z₀) ^ 2 * ((Q z₀) ^ 2 - 1) := by
        have h1 : 0 < 1 - Complex.normSq z₀ := sub_pos.mpr hns_lt
        have h2 : 0 < (Q z₀) ^ 2 - 1 := by nlinarith
        positivity
      linarith only [h_nonpos, h_mul_curv, h4Q, hsplit, hpos_final]
  intro z hz
  have h1z : 0 < 1 - Complex.normSq z := by
    have : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  calc
    ρ (f z) * ‖deriv f z‖ = Q z * (2 / (1 - Complex.normSq z)) := by
      dsimp [Q]; field_simp [h1z.ne']
    _ ≤ 1 * (2 / (1 - Complex.normSq z)) := mul_le_mul_of_nonneg_right (hz₀_le1 z hz) (by positivity)
    _ = 2 / (1 - Complex.normSq z) := one_mul _

/-! ## 4. Radial `arsinh` distortion bound -/

private noncomputable def Φ (r : ℝ) : ℝ :=
  Real.arsinh (Real.sqrt 2 / 50 * Real.log r)

private lemma Hfun_le_sqrt {r : ℝ} (hr : 0 < r) :
    Hfun (r ^ 2) ≤ Real.sqrt (50 ^ 2 + 2 * (Real.log r) ^ 2) := by
  have hmax : 1 + r ^ 2 ≤ 2 * max 1 (r ^ 2) := by
    rcases le_total 1 (r ^ 2) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hlog_max : Real.log (1 + r ^ 2) ≤ Real.log 2 + Real.log (max 1 (r ^ 2)) := by
    have := Real.log_le_log (by positivity) hmax
    rwa [Real.log_mul two_ne_zero (by positivity)] at this
  have hlog_r_eq : Real.log (r ^ 2) = 2 * Real.log r := by rw [Real.log_pow]; ring
  have hdiff : Real.log (max 1 (r ^ 2)) - Real.log r ≤ |Real.log r| := by
    rcases le_or_gt 1 r with hr1 | hr1
    · have h1r2 : 1 ≤ r ^ 2 := by nlinarith
      rw [max_eq_right h1r2, hlog_r_eq, abs_of_nonneg (Real.log_nonneg hr1)]
      linarith
    · have hr21 : r ^ 2 ≤ 1 := by nlinarith
      rw [max_eq_left hr21, Real.log_one, zero_sub, abs_of_neg (Real.log_neg hr hr1)]
  have hH_le : Hfun (r ^ 2) ≤ 33 + |Real.log r| := by
    dsimp [Hfun]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have : (1 / 2 : ℝ) * Real.log (r ^ 2) = Real.log r := by rw [hlog_r_eq]; ring
    linarith
  have hsq_le : (33 + |Real.log r|) ^ 2 ≤ 50 ^ 2 + 2 * (Real.log r) ^ 2 := by
    have h1 : (|Real.log r| - 33) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [sq_abs (Real.log r)]
  calc
    Hfun (r ^ 2) ≤ 33 + |Real.log r| := hH_le
    _ ≤ Real.sqrt ((33 + |Real.log r|) ^ 2) :=
      le_of_eq (Real.sqrt_sq (by positivity : 0 ≤ 33 + |Real.log r|)).symm
    _ ≤ Real.sqrt (50 ^ 2 + 2 * (Real.log r) ^ 2) := Real.sqrt_le_sqrt hsq_le

private lemma arsinh_ratio_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2))
    (h01 : ∀ z ∈ ball 0 2, f z ≠ 0 ∧ f z ≠ 1) {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    |Φ ‖f w‖ - Φ ‖f 0‖| ≤ 80 * ‖w‖ := by
  let ψ : ℝ → ℝ := fun t => Real.arsinh ((Real.sqrt 2 / 100) * Real.log (Complex.normSq (f ((t : ℂ) * w))))
  have hψ_at : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) * w‖ < 1 / 2 := fun t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc
      t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
      _ < 1 / 2 := by linarith
  have hψ_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ
        ((Real.sqrt 2 / 100) *
          (2 * ((f ((t : ℂ) * w)).re * (w * deriv f ((t : ℂ) * w)).re +
            (f ((t : ℂ) * w)).im * (w * deriv f ((t : ℂ) * w)).im) /
            Complex.normSq (f ((t : ℂ) * w))) /
          Real.sqrt (1 + ((Real.sqrt 2 / 100) * Real.log (Complex.normSq (f ((t : ℂ) * w)))) ^ 2)) t := by
    intro t ht
    have hz_ball2 : (t : ℂ) * w ∈ ball 0 2 := by
      rw [mem_ball, dist_zero_right]; linarith [hψ_at t ht]
    have hf_at : HasDerivAt f (deriv f ((t : ℂ) * w)) ((t : ℂ) * w) :=
      hf.hasDerivAt (isOpen_ball.mem_nhds hz_ball2)
    have hγ : HasDerivAt (fun x : ℝ => f ((x : ℂ) * w)) (w * deriv f ((t : ℂ) * w)) t :=
      ((hf_at.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const w)).comp_ofReal).congr_deriv
        (by ring)
    have hns := hasDerivAt_normSq_comp hγ
    have hns_pos : 0 < Complex.normSq (f ((t : ℂ) * w)) :=
      Complex.normSq_pos.mpr (h01 _ hz_ball2).1
    have hlog := ((Real.hasDerivAt_log hns_pos.ne').comp t hns).const_mul (Real.sqrt 2 / 100)
    have hars := (Real.hasDerivAt_arsinh _).comp t hlog
    refine hars.congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(Real.sqrt 2 / 100) *
          (2 * ((f ((t : ℂ) * w)).re * (w * deriv f ((t : ℂ) * w)).re +
            (f ((t : ℂ) * w)).im * (w * deriv f ((t : ℂ) * w)).im) /
            Complex.normSq (f ((t : ℂ) * w))) /
          Real.sqrt (1 + ((Real.sqrt 2 / 100) * Real.log (Complex.normSq (f ((t : ℂ) * w)))) ^ 2)‖ ≤
        80 * ‖w‖ := by
    intro t ht
    set z := (t : ℂ) * w
    have hz_lt : ‖z‖ < 1 / 2 := hψ_at t ht
    have hz1 : z ∈ ball 0 1 := by rw [mem_ball, dist_zero_right]; linarith
    have hz2 : z ∈ ball 0 2 := by rw [mem_ball, dist_zero_right]; linarith
    have hf0 : f z ≠ 0 := (h01 z hz2).1
    have hf1 : f z ≠ 1 := (h01 z hz2).2
    have hr_pos : 0 < ‖f z‖ := norm_pos_iff.mpr hf0
    have hcs : |((f z).re * (w * deriv f z).re + (f z).im * (w * deriv f z).im)| ≤
        ‖f z‖ * ‖w * deriv f z‖ := by
      have hsq : ((f z).re * (w * deriv f z).re + (f z).im * (w * deriv f z).im) ^ 2 ≤
          ((f z).re ^ 2 + (f z).im ^ 2) * ((w * deriv f z).re ^ 2 + (w * deriv f z).im ^ 2) := by
        nlinarith [sq_nonneg ((f z).re * (w * deriv f z).im - (f z).im * (w * deriv f z).re)]
      have hnn : 0 ≤ ‖f z‖ * ‖w * deriv f z‖ := by positivity
      refine (sq_le_sq.mp ?_).trans_eq (abs_of_nonneg hnn)
      calc
        ((f z).re * (w * deriv f z).re + (f z).im * (w * deriv f z).im) ^ 2
            ≤ ((f z).re ^ 2 + (f z).im ^ 2) * ((w * deriv f z).re ^ 2 + (w * deriv f z).im ^ 2) := hsq
        _ = (‖f z‖ * ‖w * deriv f z‖) ^ 2 := by
          rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply (f z), Complex.normSq_apply (w * deriv f z)]
          ring
    have hsqrt_id :
        Real.sqrt (1 + ((Real.sqrt 2 / 100) * Real.log (Complex.normSq (f z))) ^ 2) =
          Real.sqrt (50 ^ 2 + 2 * (Real.log ‖f z‖) ^ 2) / 50 := by
      have hlog_eq : Real.log (Complex.normSq (f z)) = 2 * Real.log ‖f z‖ := by
        rw [Complex.normSq_eq_norm_sq, Real.log_pow]; ring
      rw [hlog_eq]
      have heq : 1 + (Real.sqrt 2 / 100 * (2 * Real.log ‖f z‖)) ^ 2 =
          (50 ^ 2 + 2 * Real.log ‖f z‖ ^ 2) / 50 ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]
        ring
      rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    have hH_le : Hfun (‖f z‖ ^ 2) ≤ Real.sqrt (50 ^ 2 + 2 * (Real.log ‖f z‖) ^ 2) :=
      Hfun_le_sqrt hr_pos
    have hAS := ahlfors_schwarz_disk hf h01 z hz1
    have hρ_lb := ρ_lower_bound hf0 hf1
    have hL_pos : 0 < Hfun (Complex.normSq (f z)) :=
      by linarith [Hfun_ge_32 (Complex.normSq_pos.mpr hf0)]
    have hAS2 : ‖deriv f z‖ / (‖f z‖ * Hfun (Complex.normSq (f z))) ≤ 16 * (8 / 3) := by
      have h1 : (1 / 16 : ℝ) * (‖deriv f z‖ / (‖f z‖ * Hfun (Complex.normSq (f z)))) ≤
          ρ (f z) * ‖deriv f z‖ := by
        calc
          (1 / 16 : ℝ) * (‖deriv f z‖ / (‖f z‖ * Hfun (Complex.normSq (f z)))) =
              ((1 / 16 : ℝ) / (‖f z‖ * Hfun (Complex.normSq (f z)))) * ‖deriv f z‖ := by ring
          _ ≤ ρ (f z) * ‖deriv f z‖ := mul_le_mul_of_nonneg_right hρ_lb (norm_nonneg _)
      have h2 : 2 / (1 - Complex.normSq z) ≤ 8 / 3 := by
        have h34 : 3 / 4 ≤ 1 - Complex.normSq z := by
          rw [Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg z]
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have h_ratio : ‖deriv f z‖ / (‖f z‖ * Real.sqrt (50 ^ 2 + 2 * (Real.log ‖f z‖) ^ 2)) ≤
        16 * (8 / 3) := by
      have h1 : Hfun (Complex.normSq (f z)) ≤ Real.sqrt (50 ^ 2 + 2 * (Real.log ‖f z‖) ^ 2) := by
        simpa [Complex.normSq_eq_norm_sq] using hH_le
      calc
        ‖deriv f z‖ / (‖f z‖ * Real.sqrt (50 ^ 2 + 2 * (Real.log ‖f z‖) ^ 2)) ≤
            ‖deriv f z‖ / (‖f z‖ * Hfun (Complex.normSq (f z))) := by
          gcongr
        _ ≤ 16 * (8 / 3) := hAS2
    rw [Real.norm_eq_abs, hsqrt_id]
    have hsqrt_pos : 0 < Real.sqrt (50 ^ 2 + 2 * (Real.log ‖f z‖) ^ 2) := by positivity
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h50pos : (0 : ℝ) < 50 := by norm_num
    have h100pos : (0 : ℝ) < 100 := by norm_num
    have hrt2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr h2pos
    have hr2pos : (0 : ℝ) < ‖f z‖ ^ 2 := by positivity
    simp only [abs_div, abs_mul, abs_of_pos hrt2pos, abs_of_pos h100pos, abs_of_pos h2pos,
      abs_of_pos hr2pos, abs_of_pos hsqrt_pos, abs_of_pos h50pos, Complex.normSq_eq_norm_sq]
    calc
      Real.sqrt 2 / 100 * (2 * |(f z).re * (w * deriv f z).re + (f z).im * (w * deriv f z).im| / ‖f z‖ ^ 2) /
          (Real.sqrt (50 ^ 2 + 2 * Real.log ‖f z‖ ^ 2) / 50)
          ≤ Real.sqrt 2 / 100 * (2 * (‖f z‖ * (‖w‖ * ‖deriv f z‖)) / ‖f z‖ ^ 2) /
              (Real.sqrt (50 ^ 2 + 2 * Real.log ‖f z‖ ^ 2) / 50) := by
        have hcs' : |(f z).re * (w * deriv f z).re + (f z).im * (w * deriv f z).im| ≤
            ‖f z‖ * (‖w‖ * ‖deriv f z‖) := by simpa [norm_mul] using hcs
        gcongr
      _ = Real.sqrt 2 * ‖w‖ * (‖deriv f z‖ / (‖f z‖ * Real.sqrt (50 ^ 2 + 2 * Real.log ‖f z‖ ^ 2))) := by
        field_simp [hr_pos.ne', hsqrt_pos.ne']
        ring
      _ ≤ 1.5 * ‖w‖ * (16 * (8 / 3)) := by
        have hrt2 : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul (mul_le_mul_of_nonneg_right hrt2 (norm_nonneg w)) h_ratio (by positivity) (by positivity)
      _ ≤ 80 * ‖w‖ := by nlinarith [norm_nonneg w]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hψ_diff t ht).hasDerivWithinAt) hbound (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
  have h_diff_eq : ψ 1 - ψ 0 = Φ ‖f w‖ - Φ ‖f 0‖ := by
    dsimp [ψ, Φ]
    simp only [one_mul, zero_mul, Complex.normSq_eq_norm_sq, Real.log_pow]
    congr 2 <;> ring
  have h10 : ‖(0 : ℝ) - 1‖ = 1 := by simp
  rw [Real.norm_eq_abs, h10, mul_one, ← abs_neg, neg_sub] at hmvt
  simpa [h_diff_eq] using hmvt

/-! ## 5. Algebraic unpacking of `|Φ r₁ - Φ r₀| ≤ η` -/

private lemma arsinh_unpack_single {α η M₀ r₀ r₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hsinh : Real.sinh η ≤ 1 - α)
    (hM₀ : 1 ≤ M₀) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₀_le : r₀ ≤ M₀)
    (hdist : |Φ r₁ - Φ r₀| ≤ η) :
    r₁ ≤ Real.exp (50 * Real.sinh (Φ M₀ + η) + 50) * r₀ ^ α := by
  let k : ℝ := Real.sqrt 2 / 50
  have hk : 0 < k := by positivity
  have hk_inv : 1 / k ≤ 50 := by
    dsimp [k]
    have h1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [one_div_div]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    linarith
  let s₀ : ℝ := Φ r₀
  let s₁ : ℝ := Φ r₁
  let y₀ : ℝ := k * Real.log r₀
  let y₁ : ℝ := k * Real.log r₁
  have hy₀ : Real.sinh s₀ = y₀ := Real.sinh_arsinh y₀
  have hy₁ : Real.sinh s₁ = y₁ := Real.sinh_arsinh y₁
  have hs_le : s₁ ≤ s₀ + η := by linarith [(abs_le.mp hdist).2]
  have hs_abs : |s₁ - s₀| ≤ η := abs_le.mpr (abs_le.mp hdist)
  have h_upper_big : Real.sinh s₁ ≤ Real.sinh (Φ M₀ + η) := by
    refine Real.sinh_le_sinh.mpr ?_
    have hΦ_mono : s₀ ≤ Φ M₀ := by
      dsimp [s₀, Φ]
      exact Real.arsinh_le_arsinh.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log hr₀ hr₀_le) hk.le)
    linarith
  have hC1 : 0 ≤ Real.sinh (Φ M₀ + η) := by
    rw [← Real.sinh_zero]
    refine Real.sinh_le_sinh.mpr ?_
    have h0_le : 0 ≤ Φ M₀ := by
      dsimp [Φ]
      rw [← Real.arsinh_zero]
      exact Real.arsinh_le_arsinh.mpr (mul_nonneg hk.le (Real.log_nonneg hM₀))
    linarith
  have h_log_bd : Real.log r₁ ≤ Real.log (Real.exp (50 * Real.sinh (Φ M₀ + η) + 50) * r₀ ^ α) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hr₀ α).ne',
      Real.log_exp, Real.rpow_def_of_pos hr₀ α, Real.log_exp]
    rcases le_or_gt r₀ 1 with hr_le1 | hr_gt1
    · have hy₀_le0 : y₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (Real.log_nonpos hr₀.le hr_le1)
      have h_sinh_add : y₁ = y₀ * Real.cosh (s₁ - s₀) + Real.cosh s₀ * Real.sinh (s₁ - s₀) := by
        rw [← hy₁, ← hy₀]
        conv_lhs => rw [show s₁ = s₀ + (s₁ - s₀) by ring, Real.sinh_add]
      have h_cosh_diff : 1 ≤ Real.cosh (s₁ - s₀) := Real.one_le_cosh _
      have h_term1 : y₀ * Real.cosh (s₁ - s₀) ≤ y₀ := by nlinarith
      have h_cosh0 : Real.cosh s₀ ≤ 1 - y₀ := by
        have hsq : Real.cosh s₀ ^ 2 = y₀ ^ 2 + 1 := by rw [← hy₀, Real.cosh_sq]
        have h1y : 0 ≤ 1 - y₀ := by linarith
        nlinarith [sq_nonneg (Real.cosh s₀), sq_nonneg (1 - y₀)]
      have h_sinh_diff : Real.sinh (s₁ - s₀) ≤ Real.sinh η :=
        Real.sinh_le_sinh.mpr (abs_le.mp hs_abs).2
      have h_sinh_diff_nn : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.mpr hη.le
      have h_pos_part : Real.cosh s₀ * Real.sinh (s₁ - s₀) ≤ (1 - y₀) * Real.sinh η := by
        by_cases hsdiff : 0 ≤ Real.sinh (s₁ - s₀)
        · exact mul_le_mul h_cosh0 h_sinh_diff hsdiff (by linarith)
        · have h1 : Real.cosh s₀ * Real.sinh (s₁ - s₀) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.cosh_pos s₀).le (le_of_not_ge hsdiff)
          have h2 : 0 ≤ (1 - y₀) * Real.sinh η := mul_nonneg (by linarith) h_sinh_diff_nn
          linarith
      have hy₁_le : y₁ ≤ (1 - Real.sinh η) * y₀ + Real.sinh η := by linarith
      have hy₁_le2 : y₁ ≤ α * y₀ + Real.sinh η := by
        have : (1 - Real.sinh η) * y₀ ≤ α * y₀ := by nlinarith
        linarith
      have hlog_step : Real.log r₁ ≤ α * Real.log r₀ + (1 / k) * Real.sinh η := by
        have hmul_k : k * Real.log r₁ ≤ k * (α * Real.log r₀) + Real.sinh η := by
          dsimp [y₁, y₀] at hy₁_le2
          linarith
        have hdiv_k := mul_le_mul_of_nonneg_left hmul_k (inv_pos.mpr hk).le
        rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul, one_mul] at hdiv_k
        simpa [one_div] using hdiv_k
      have hsinh1 : Real.sinh η ≤ 1 := by linarith
      have h1k_le : (1 / k) * Real.sinh η ≤ 50 := by
        calc
          (1 / k) * Real.sinh η ≤ 50 * 1 := mul_le_mul hk_inv hsinh1 h_sinh_diff_nn (by norm_num)
          _ = 50 := mul_one 50
      have hexp1 : 0 ≤ 50 * Real.sinh (Φ M₀ + η) := mul_nonneg (by norm_num) hC1
      linarith
    · have hy₁_le : k * Real.log r₁ ≤ Real.sinh (Φ M₀ + η) := by simpa [y₁, ← hy₁] using h_upper_big
      have hlog1 : Real.log r₁ ≤ (1 / k) * Real.sinh (Φ M₀ + η) := by
        have := mul_le_mul_of_nonneg_left hy₁_le (inv_pos.mpr hk).le
        rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul] at this
        simpa [one_div] using this
      have h1k : (1 / k) * Real.sinh (Φ M₀ + η) ≤ 50 * Real.sinh (Φ M₀ + η) :=
        mul_le_mul_of_nonneg_right hk_inv hC1
      have hα_log : 0 ≤ α * Real.log r₀ := mul_nonneg hα0.le (Real.log_nonneg hr_gt1.le)
      linarith
  have h_res := Real.exp_le_exp.mpr h_log_bd
  rwa [Real.exp_log hr₁, Real.exp_log (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr₀ α))] at h_res

private lemma arsinh_unpack_bounds {α η M₀ r₀ r₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hsinh : Real.sinh η ≤ 1 - α)
    (hM₀ : 1 ≤ M₀) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₀_le : r₀ ≤ M₀)
    (hdist : |Φ r₁ - Φ r₀| ≤ η) :
    r₁ ≤ max M₀ (Real.exp (50 * Real.sinh (Φ M₀ + η) + 50)) * r₀ ^ α ∧
    r₀ ≤ max M₀ (Real.exp (50 * Real.sinh (Φ M₀ + η) + 50)) * r₁ ^ α := by
  let C : ℝ := max M₀ (Real.exp (50 * Real.sinh (Φ M₀ + η) + 50))
  have hC_nn : 0 ≤ C := le_trans zero_le_one (le_trans hM₀ (le_max_left _ _))
  have h1 : r₁ ≤ C * r₀ ^ α := by
    have h_raw := arsinh_unpack_single hα0 hα1 hη hsinh hM₀ hr₀ hr₁ hr₀_le hdist
    exact h_raw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hr₀ α).le)
  have h2 : r₀ ≤ C * r₁ ^ α := by
    rcases le_or_gt r₁ 1 with hr₁_le1 | hr₁_gt1
    · have h_raw := arsinh_unpack_single hα0 hα1 hη hsinh (le_refl 1) hr₁ hr₀ hr₁_le1
        (by simpa [abs_sub_comm] using hdist)
      have h_mono : Real.sinh (Φ 1 + η) ≤ Real.sinh (Φ M₀ + η) := by
        refine Real.sinh_le_sinh.mpr ?_
        have hlog1 : Real.log 1 ≤ Real.log M₀ := Real.log_le_log zero_lt_one hM₀
        have hk : (0 : ℝ) ≤ Real.sqrt 2 / 50 := by positivity
        have hars : Φ 1 ≤ Φ M₀ := Real.arsinh_le_arsinh.mpr (mul_le_mul_of_nonneg_left hlog1 hk)
        linarith
      have hC_exp : Real.exp (50 * Real.sinh (Φ 1 + η) + 50) ≤ C := by
        refine le_trans (Real.exp_le_exp.mpr (by linarith)) (le_max_right _ _)
      exact h_raw.trans (mul_le_mul_of_nonneg_right hC_exp (Real.rpow_pos_of_pos hr₁ α).le)
    · have hr₁_pow : 1 ≤ r₁ ^ α := Real.one_le_rpow hr₁_gt1.le hα0.le
      calc
        r₀ ≤ M₀ := hr₀_le
        _ ≤ C := le_max_left _ _
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * r₁ ^ α := mul_le_mul_of_nonneg_left hr₁_pow hC_nn
  exact ⟨h1, h2⟩

private lemma arsinh_two_sided_bound {η m₀ M₀ r₀ r₁ : ℝ}
    (hm₀ : 0 < m₀) (_hmM : m₀ ≤ M₀) (hr₀_lb : m₀ ≤ r₀) (hr₀_ub : r₀ ≤ M₀) (hr₁ : 0 < r₁)
    (hdist : |Φ r₁ - Φ r₀| ≤ η) :
    Real.exp (-(50 / Real.sqrt 2) * |Real.sinh (Φ m₀ - η)|) ≤ r₁ ∧
    r₁ ≤ Real.exp ((50 / Real.sqrt 2) * |Real.sinh (Φ M₀ + η)|) := by
  let k : ℝ := Real.sqrt 2 / 50
  have hk : 0 < k := by positivity
  have hr₀ : 0 < r₀ := lt_of_lt_of_le hm₀ hr₀_lb
  have hk_eq : k⁻¹ = 50 / Real.sqrt 2 := by dsimp [k]; rw [inv_div]
  have h1 : Φ m₀ - η ≤ Φ r₁ := by
    have hm_le : Φ m₀ ≤ Φ r₀ :=
      Real.arsinh_le_arsinh.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log hm₀ hr₀_lb) hk.le)
    linarith [(abs_le.mp hdist).1]
  have h2 : Φ r₁ ≤ Φ M₀ + η := by
    have hM_ge : Φ r₀ ≤ Φ M₀ :=
      Real.arsinh_le_arsinh.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log hr₀ hr₀_ub) hk.le)
    linarith [(abs_le.mp hdist).2]
  have hs1 : Real.sinh (Φ m₀ - η) ≤ k * Real.log r₁ := by
    simpa [Φ, Real.sinh_arsinh] using Real.sinh_le_sinh.mpr h1
  have hs2 : k * Real.log r₁ ≤ Real.sinh (Φ M₀ + η) := by
    simpa [Φ, Real.sinh_arsinh] using Real.sinh_le_sinh.mpr h2
  have hl1 : -(50 / Real.sqrt 2) * |Real.sinh (Φ m₀ - η)| ≤ Real.log r₁ := by
    have h_abs : -|Real.sinh (Φ m₀ - η)| ≤ Real.sinh (Φ m₀ - η) := neg_abs_le _
    have h_mul := mul_le_mul_of_nonneg_left (h_abs.trans hs1) (inv_pos.mpr hk).le
    rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul, hk_eq] at h_mul
    linarith
  have hl2 : Real.log r₁ ≤ (50 / Real.sqrt 2) * |Real.sinh (Φ M₀ + η)| := by
    have h_abs : Real.sinh (Φ M₀ + η) ≤ |Real.sinh (Φ M₀ + η)| := le_abs_self _
    have h_mul := mul_le_mul_of_nonneg_left (hs2.trans h_abs) (inv_pos.mpr hk).le
    rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul, hk_eq] at h_mul
    exact h_mul
  refine ⟨?_, ?_⟩
  · have := Real.exp_le_exp.mpr hl1
    rwa [Real.exp_log hr₁] at this
  · have := Real.exp_le_exp.mpr hl2
    rwa [Real.exp_log hr₁] at this

/-! ## 6. Main proof of `holomorphic_motion_holder_core` -/

private lemma holomorphic_motion_holder_core (X : Set ℂ) (hX : IsCompact X) (l₀ : ℂ) (R : ℝ)
    (hR : 0 < R)
    (ι : ℂ → ℂ → ℂ) (h0 : ∀ z ∈ X, ι l₀ z = z) (hinj : ∀ l ∈ ball l₀ R, InjOn (ι l) X)
    (hhol : ∀ z ∈ X, DifferentiableOn ℂ (fun l ↦ ι l z) (ball l₀ R))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ l ∈ ball l₀ δ, ∃ C : ℝ, ∀ z ∈ X, ∀ w ∈ X,
      dist (ι l z) (ι l w) ≤ C * dist z w ^ α ∧
        dist z w ≤ C * dist (ι l z) (ι l w) ^ α := by
  by_cases hsub : X.Subsingleton
  · refine ⟨R, hR, fun l _ => ⟨1, fun z hz w hw => ?_⟩⟩
    rw [hsub hz hw]
    simp [dist_self, Real.zero_rpow hα0.ne']
  · obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ X, ∃ b ∈ X, a ≠ b := by
      by_contra hno
      push Not at hno
      exact hsub fun x hx y hy => hno x hx y hy
    let d : ℝ := dist a b
    have hd_pos : 0 < d := dist_pos.mpr hab
    obtain ⟨D₀, hD₀⟩ := (Metric.isBounded_iff.mp hX.isBounded)
    let D : ℝ := max d D₀
    have hD_ge_d : d ≤ D := le_max_left _ _
    have hD_bd : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D := fun x hx y hy =>
      (hD₀ hx hy).trans (le_max_right _ _)
    have hsinh_cont : ContinuousAt Real.sinh 0 := Real.continuous_sinh.continuousAt
    have h_nb : ∀ᶠ η in 𝓝 (0 : ℝ), Real.sinh η < 1 - α :=
      hsinh_cont.eventually (gt_mem_nhds (show Real.sinh 0 < 1 - α by rw [Real.sinh_zero]; linarith))
    obtain ⟨ε, hε, hε_ball⟩ := Metric.eventually_nhds_iff_ball.mp h_nb
    let η : ℝ := ε / 2
    have hη_pos : 0 < η := half_pos hε
    have hsinh_η : Real.sinh η ≤ 1 - α := by
      have hmem : η ∈ ball (0 : ℝ) ε := by
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hη_pos]
        dsimp [η]; linarith [hε]
      exact (hε_ball η hmem).le
    let δ : ℝ := min (R / 4) (η * R / 160)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ_pos, fun l hl => ?_⟩
    have hl_R : l ∈ ball l₀ R := by
      rw [mem_ball] at hl ⊢
      exact hl.trans_le (le_trans (min_le_left _ _) (by linarith))
    let ζl : ℂ := ((2 / R : ℝ) : ℂ) * (l - l₀)
    have hζl_norm : ‖ζl‖ < 1 / 2 := by
      have h1 : dist l l₀ < R / 4 := (mem_ball.mp hl).trans_le (min_le_left _ _)
      rw [dist_eq_norm] at h1
      dsimp [ζl]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        (2 / R) * ‖l - l₀‖ < (2 / R) * (R / 4) := by gcongr
        _ = 1 / 2 := by field_simp [hR.ne']; norm_num
    have h80_ζl : 80 * ‖ζl‖ ≤ η := by
      have h1 : dist l l₀ < η * R / 160 := (mem_ball.mp hl).trans_le (min_le_right _ _)
      rw [dist_eq_norm] at h1
      dsimp [ζl]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        80 * ((2 / R) * ‖l - l₀‖) ≤ 80 * ((2 / R) * (η * R / 160)) := by gcongr
        _ = η := by field_simp [hR.ne']; norm_num
    have h_resc_mem : ∀ ζ ∈ ball (0 : ℂ) 2, l₀ + ((R / 2 : ℝ) : ℂ) * ζ ∈ ball l₀ R := fun ζ hζ => by
      rw [mem_ball, dist_zero_right] at hζ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      calc
        (R / 2) * ‖ζ‖ < (R / 2) * 2 := by gcongr
        _ = R := by ring
    have h_resc_at : l₀ + ((R / 2 : ℝ) : ℂ) * ζl = l := by
      dsimp [ζl]
      have : ((R / 2 : ℝ) : ℂ) * ((2 / R : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        norm_cast
        field_simp [hR.ne']
      rw [← mul_assoc, this, one_mul, add_sub_cancel]
    have h_ratio_bound : ∀ {x y z : ℂ}, x ∈ X → y ∈ X → z ∈ X →
        x ≠ y → y ≠ z → x ≠ z →
        |Φ (dist (ι l x) (ι l z) / dist (ι l y) (ι l z)) -
          Φ (dist x z / dist y z)| ≤ η := by
      intro x y z hx hy hz hxy hyz hxz
      let f : ℂ → ℂ := fun ζ =>
        (ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) x - ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) z) /
        (ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) y - ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) z)
      have hmap_diff : DifferentiableOn ℂ (fun ζ : ℂ => l₀ + ((R / 2 : ℝ) : ℂ) * ζ) (ball 0 2) :=
        (differentiableOn_const l₀).add ((differentiableOn_const _).mul differentiableOn_id)
      have hfx : DifferentiableOn ℂ (fun ζ => ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) x) (ball 0 2) :=
        (hhol x hx).comp hmap_diff (fun ζ hζ => h_resc_mem ζ hζ)
      have hfy : DifferentiableOn ℂ (fun ζ => ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) y) (ball 0 2) :=
        (hhol y hy).comp hmap_diff (fun ζ hζ => h_resc_mem ζ hζ)
      have hfz : DifferentiableOn ℂ (fun ζ => ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) z) (ball 0 2) :=
        (hhol z hz).comp hmap_diff (fun ζ hζ => h_resc_mem ζ hζ)
      have hden_ne : ∀ ζ ∈ ball (0 : ℂ) 2,
          ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) y - ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) z ≠ 0 :=
        fun ζ hζ heq => hyz ((hinj _ (h_resc_mem ζ hζ)) hy hz (sub_eq_zero.mp heq))
      have hf_diff : DifferentiableOn ℂ f (ball 0 2) :=
        (hfx.sub hfz).div (hfy.sub hfz) hden_ne
      have h01 : ∀ ζ ∈ ball (0 : ℂ) 2, f ζ ≠ 0 ∧ f ζ ≠ 1 := fun ζ hζ => by
        have hm := h_resc_mem ζ hζ
        have h1 : f ζ ≠ 0 :=
          div_ne_zero (fun heq => hxz ((hinj _ hm) hx hz (sub_eq_zero.mp heq))) (hden_ne ζ hζ)
        have h2 : f ζ ≠ 1 := fun heq => by
          have heq1 := (div_eq_one_iff_eq (hden_ne ζ hζ)).mp heq
          have heq' : ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) x = ι (l₀ + ((R / 2 : ℝ) : ℂ) * ζ) y := by linear_combination heq1
          exact hxy ((hinj _ hm) hx hy heq')
        exact ⟨h1, h2⟩
      have hAB := arsinh_ratio_bound hf_diff h01 hζl_norm
      have hf0_eq : ‖f 0‖ = dist x z / dist y z := by
        dsimp [f]
        simp only [mul_zero, add_zero, h0 x hx, h0 y hy, h0 z hz, norm_div, dist_eq_norm]
      have hfζ_eq : ‖f ζl‖ = dist (ι l x) (ι l z) / dist (ι l y) (ι l z) := by
        dsimp [f]
        rw [h_resc_at, norm_div, dist_eq_norm, dist_eq_norm]
      rw [hfζ_eq, hf0_eq] at hAB
      exact hAB.trans h80_ζl
    let Dl : ℝ := dist (ι l a) (ι l b)
    have hDl_pos : 0 < Dl := dist_pos.mpr fun heq => hab (hinj l hl_R ha hb heq)
    let m_out : ℝ := Real.exp (-(50 / Real.sqrt 2) * |Real.sinh (Φ (1 / 2) - η)|)
    let M_out : ℝ := Real.exp ((50 / Real.sqrt 2) * |Real.sinh (Φ (D / d) + η)|)
    let m_l : ℝ := min 1 m_out
    let M_l : ℝ := max 1 M_out
    have hm_l_pos : 0 < m_l := lt_min zero_lt_one (Real.exp_pos _)
    have hM_l_ge1 : 1 ≤ M_l := le_max_left _ _
    have hm_l_le1 : m_l ≤ 1 := min_le_left _ _
    have h_anchor : ∀ u ∈ ({a, b} : Set ℂ), ∀ w ∈ X, d / 2 ≤ dist u w →
        m_l * Dl ≤ dist (ι l u) (ι l w) ∧ dist (ι l u) (ι l w) ≤ M_l * Dl := by
      intro u hu w hw hdw
      rcases hu with hu | hu
      · rw [hu] at hdw ⊢
        by_cases hwb : w = b
        · rw [hwb]
          refine ⟨by nlinarith, by nlinarith⟩
        · have hu_ne_w : a ≠ w := fun heq => by subst heq; simp at hdw; linarith
          have hr₀_lb : 1 / 2 ≤ dist w a / dist b a := by
            rw [dist_comm b a, dist_comm w a, div_le_div_iff₀ zero_lt_two hd_pos]
            change 1 * d ≤ dist a w * 2
            linarith
          have hr₀_ub : dist w a / dist b a ≤ D / d := by
            rw [dist_comm b a]
            exact div_le_div_of_nonneg_right (hD_bd w hw a ha) hd_pos.le
          have hr₁_pos : 0 < dist (ι l w) (ι l a) / dist (ι l b) (ι l a) :=
            div_pos (dist_pos.mpr fun heq => hu_ne_w (hinj l hl_R ha hw heq.symm))
              (by rw [dist_comm]; exact hDl_pos)
          have hdist_w := h_ratio_bound hw hb ha hwb hab.symm hu_ne_w.symm
          have h2s := arsinh_two_sided_bound (by norm_num) (by
            have : 1 ≤ D / d := (one_le_div hd_pos).mpr hD_ge_d
            linarith) hr₀_lb hr₀_ub hr₁_pos hdist_w
          rw [dist_comm (ι l b) (ι l a), dist_comm (ι l w) (ι l a)] at h2s

          change m_out ≤ dist (ι l a) (ι l w) / Dl ∧ dist (ι l a) (ι l w) / Dl ≤ M_out at h2s
          refine ⟨?_, ?_⟩
          · calc
              m_l * Dl ≤ m_out * Dl := mul_le_mul_of_nonneg_right (min_le_right _ _) hDl_pos.le
              _ ≤ dist (ι l a) (ι l w) := (le_div_iff₀ hDl_pos).mp h2s.1
          · calc
              dist (ι l a) (ι l w) ≤ M_out * Dl := (div_le_iff₀ hDl_pos).mp h2s.2
              _ ≤ M_l * Dl := mul_le_mul_of_nonneg_right (le_max_right _ _) hDl_pos.le
      · rw [Set.mem_singleton_iff] at hu; rw [hu] at hdw ⊢
        by_cases hwa : w = a
        ·
          rw [hwa, dist_comm (ι l b) (ι l a)]
          refine ⟨by nlinarith, by nlinarith⟩
        · have hu_ne_w : b ≠ w := fun heq => by subst heq; simp at hdw; linarith
          have hr₀_lb : 1 / 2 ≤ dist w b / dist a b := by
            rw [div_le_div_iff₀ zero_lt_two hd_pos, dist_comm w b]
            change 1 * d ≤ dist b w * 2
            linarith
          have hr₀_ub : dist w b / dist a b ≤ D / d :=
            div_le_div_of_nonneg_right (hD_bd w hw b hb) hd_pos.le
          have hr₁_pos : 0 < dist (ι l w) (ι l b) / dist (ι l a) (ι l b) :=
            div_pos (dist_pos.mpr fun heq => hu_ne_w (hinj l hl_R hb hw heq.symm)) hDl_pos
          have hdist_w := h_ratio_bound hw ha hb hwa hab hu_ne_w.symm
          have h2s := arsinh_two_sided_bound (by norm_num) (by
            have : 1 ≤ D / d := (one_le_div hd_pos).mpr hD_ge_d
            linarith) hr₀_lb hr₀_ub hr₁_pos hdist_w
          rw [dist_comm (ι l w) (ι l b)] at h2s
          change m_out ≤ dist (ι l b) (ι l w) / Dl ∧ dist (ι l b) (ι l w) / Dl ≤ M_out at h2s
          refine ⟨?_, ?_⟩
          · calc
              m_l * Dl ≤ m_out * Dl := mul_le_mul_of_nonneg_right (min_le_right _ _) hDl_pos.le
              _ ≤ dist (ι l b) (ι l w) := (le_div_iff₀ hDl_pos).mp h2s.1
          · calc
              dist (ι l b) (ι l w) ≤ M_out * Dl := (div_le_iff₀ hDl_pos).mp h2s.2
              _ ≤ M_l * Dl := mul_le_mul_of_nonneg_right (le_max_right _ _) hDl_pos.le
    let M₀ : ℝ := max 1 (2 * D / d)
    have hM₀_ge : 1 ≤ M₀ := le_max_left _ _
    let C₀ : ℝ := max M₀ (Real.exp (50 * Real.sinh (Φ M₀ + η) + 50))
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by linarith [hM₀_ge]) (le_max_left M₀ _)
    let C_fwd_1 : ℝ := M_l * Dl / (d / 2) ^ α
    let C_inv_1 : ℝ := D / (m_l * Dl) ^ α
    let C_fwd_2 : ℝ := M_l * Dl * C₀ / (d / 2) ^ α
    let C_inv_2 : ℝ := D * C₀ / (m_l * Dl) ^ α
    let C : ℝ := max (max C_fwd_1 C_inv_1) (max C_fwd_2 C_inv_2)
    refine ⟨C, fun z hz w hw => ?_⟩
    by_cases hzw : z = w
    · subst hzw
      simp [dist_self, Real.zero_rpow hα0.ne']
    · have h_choose_u : ∃ u ∈ ({a, b} : Set ℂ), d / 2 ≤ dist u w := by
        have htri : d ≤ dist a w + dist b w := by
          calc
            d = dist a b := rfl
            _ ≤ dist a w + dist w b := dist_triangle a w b
            _ = dist a w + dist b w := by rw [dist_comm w b]
        by_cases ha_ok : d / 2 ≤ dist a w
        · exact ⟨a, Or.inl rfl, ha_ok⟩
        · exact ⟨b, Or.inr rfl, by linarith⟩
      obtain ⟨u, hu_mem, hduw⟩ := h_choose_u
      have hu_X : u ∈ X := by rcases hu_mem with rfl | rfl <;> assumption
      have hu_ne_w : u ≠ w := fun heq => by subst heq; simp at hduw; linarith
      obtain ⟨hl_lb, hl_ub⟩ := h_anchor u hu_mem w hw hduw
      have hduw_ub : dist u w ≤ D := hD_bd u hu_X w hw
      have hduw_pos : 0 < dist u w := lt_of_lt_of_le (half_pos hd_pos) hduw
      have hl_uw_pos : 0 < dist (ι l u) (ι l w) := lt_of_lt_of_le (mul_pos hm_l_pos hDl_pos) hl_lb
      by_cases hzu : z = u
      · subst hzu
        have hC1 : C_fwd_1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
        have hC2 : C_inv_1 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
        have h_pow1 : (d / 2) ^ α ≤ dist z w ^ α :=
          Real.rpow_le_rpow (half_pos hd_pos).le hduw hα0.le
        have h_pow2 : (m_l * Dl) ^ α ≤ dist (ι l z) (ι l w) ^ α :=
          Real.rpow_le_rpow (mul_pos hm_l_pos hDl_pos).le hl_lb hα0.le
        refine ⟨?_, ?_⟩
        · calc
            dist (ι l z) (ι l w) ≤ M_l * Dl := hl_ub
            _ = C_fwd_1 * (d / 2) ^ α := by
              dsimp [C_fwd_1]; field_simp [(Real.rpow_pos_of_pos (half_pos hd_pos) α).ne']
            _ ≤ C * dist z w ^ α := mul_le_mul hC1 h_pow1 (Real.rpow_pos_of_pos (half_pos hd_pos) α).le
              (by exact le_trans (by positivity) hC1)
        · calc
            dist z w ≤ D := hduw_ub
            _ = C_inv_1 * (m_l * Dl) ^ α := by
              dsimp [C_inv_1]; field_simp [(Real.rpow_pos_of_pos (mul_pos hm_l_pos hDl_pos) α).ne']
            _ ≤ C * dist (ι l z) (ι l w) ^ α := mul_le_mul hC2 h_pow2
              (Real.rpow_pos_of_pos (mul_pos hm_l_pos hDl_pos) α).le (by exact le_trans (by positivity) hC2)
      · have hr₀_pos : 0 < dist z w / dist u w := div_pos (dist_pos.mpr hzw) hduw_pos
        have hr₁_pos : 0 < dist (ι l z) (ι l w) / dist (ι l u) (ι l w) :=
          div_pos (dist_pos.mpr fun heq => hzw (hinj l hl_R hz hw heq)) hl_uw_pos
        have hr₀_ub : dist z w / dist u w ≤ M₀ := by
          have h1 : dist z w / dist u w ≤ D / (d / 2) :=
            div_le_div₀ (by positivity) (hD_bd z hz w hw) (half_pos hd_pos) hduw
          have h2 : D / (d / 2) = 2 * D / d := by ring
          exact h1.trans (h2 ▸ le_max_right 1 (2 * D / d))
        have hdist_z := h_ratio_bound hz hu_X hw hzu hu_ne_w hzw
        obtain ⟨h_fwd, h_inv⟩ := arsinh_unpack_bounds hα0 hα1 hη_pos hsinh_η hM₀_ge hr₀_pos hr₁_pos
          hr₀_ub hdist_z
        rw [Real.div_rpow dist_nonneg hduw_pos.le] at h_fwd
        rw [Real.div_rpow dist_nonneg hl_uw_pos.le] at h_inv
        have h_fwd' : dist (ι l z) (ι l w) ≤
            (dist (ι l u) (ι l w) / dist u w ^ α) * C₀ * dist z w ^ α := by
          have := mul_le_mul_of_nonneg_right h_fwd hl_uw_pos.le
          rw [div_mul_cancel₀ _ hl_uw_pos.ne'] at this
          linarith [show C₀ * (dist z w ^ α / dist u w ^ α) * dist (ι l u) (ι l w) =
            (dist (ι l u) (ι l w) / dist u w ^ α) * C₀ * dist z w ^ α by ring]
        have h_inv' : dist z w ≤
            (dist u w / dist (ι l u) (ι l w) ^ α) * C₀ * dist (ι l z) (ι l w) ^ α := by
          have := mul_le_mul_of_nonneg_right h_inv hduw_pos.le
          rw [div_mul_cancel₀ _ hduw_pos.ne'] at this
          linarith [show C₀ * (dist (ι l z) (ι l w) ^ α / dist (ι l u) (ι l w) ^ α) * dist u w =
            (dist u w / dist (ι l u) (ι l w) ^ α) * C₀ * dist (ι l z) (ι l w) ^ α by ring]
        have h_coef_fwd : (dist (ι l u) (ι l w) / dist u w ^ α) * C₀ ≤ C_fwd_2 := by
          have h_pow1 : (d / 2) ^ α ≤ dist u w ^ α :=
            Real.rpow_le_rpow (half_pos hd_pos).le hduw hα0.le
          have h1 : dist (ι l u) (ι l w) / dist u w ^ α ≤ M_l * Dl / (d / 2) ^ α :=
            div_le_div₀ (by positivity) hl_ub (Real.rpow_pos_of_pos (half_pos hd_pos) α) h_pow1
          calc
            (dist (ι l u) (ι l w) / dist u w ^ α) * C₀ ≤ (M_l * Dl / (d / 2) ^ α) * C₀ :=
              mul_le_mul_of_nonneg_right h1 hC₀_pos.le
            _ = C_fwd_2 := by dsimp [C_fwd_2]; ring
        have h_coef_inv : (dist u w / dist (ι l u) (ι l w) ^ α) * C₀ ≤ C_inv_2 := by
          have h_pow2 : (m_l * Dl) ^ α ≤ dist (ι l u) (ι l w) ^ α :=
            Real.rpow_le_rpow (mul_pos hm_l_pos hDl_pos).le hl_lb hα0.le
          have h1 : dist u w / dist (ι l u) (ι l w) ^ α ≤ D / (m_l * Dl) ^ α :=
            div_le_div₀ (by positivity) hduw_ub (Real.rpow_pos_of_pos (mul_pos hm_l_pos hDl_pos) α) h_pow2
          calc
            (dist u w / dist (ι l u) (ι l w) ^ α) * C₀ ≤ (D / (m_l * Dl) ^ α) * C₀ :=
              mul_le_mul_of_nonneg_right h1 hC₀_pos.le
            _ = C_inv_2 := by dsimp [C_inv_2]; ring
        have hCf2 : C_fwd_2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
        have hCi2 : C_inv_2 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
        refine ⟨?_, ?_⟩
        · exact h_fwd'.trans (mul_le_mul_of_nonneg_right (h_coef_fwd.trans hCf2) (Real.rpow_nonneg dist_nonneg α))
        · exact h_inv'.trans (mul_le_mul_of_nonneg_right (h_coef_inv.trans hCi2) (Real.rpow_nonneg dist_nonneg α))

end HolomorphicMotionHelpers

theorem solution (X : Set ℂ) (hX : IsCompact X) (l₀ : ℂ) (R : ℝ)
    (hR : 0 < R)
    (ι : ℂ → ℂ → ℂ) (h0 : ∀ z ∈ X, ι l₀ z = z) (hinj : ∀ l ∈ ball l₀ R, InjOn (ι l) X)
    (hhol : ∀ z ∈ X, DifferentiableOn ℂ (fun l ↦ ι l z) (ball l₀ R))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ l ∈ ball l₀ δ, ∃ C : ℝ, ∀ z ∈ X, ∀ w ∈ X,
      dist (ι l z) (ι l w) ≤ C * dist z w ^ α := by
  obtain ⟨δ, hδ, hmain⟩ := holomorphic_motion_holder_core X hX l₀ R hR ι h0 hinj hhol α hα0 hα1
  exact ⟨δ, hδ, fun l hl => let ⟨C, hC⟩ := hmain l hl; ⟨C, fun z hz w hw => (hC z hz w hw).1⟩⟩
