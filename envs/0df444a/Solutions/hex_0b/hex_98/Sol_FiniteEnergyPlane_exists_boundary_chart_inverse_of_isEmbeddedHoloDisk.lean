-- Prove2me | solution 1 for FiniteEnergyPlane.exists_boundary_chart_inverse_of_isEmbeddedHoloDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-07T18:44:43.934941+00:00
-- url     : https://prove2.me/submissions/712a9e8f-1ad0-42e5-91cc-73a21028f180

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.hex_79.hex_85.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_leftInverse_of_injOn
import Theorems.hex_05.hex_42.Thm_FiniteEnergyPlane_exists_contDiffOn_paramInverse_of_bijective_fderiv



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem chim_ccwLoop_continuous : Continuous (ccwLoop 1) := by
  unfold ccwLoop
  have h1 : Continuous (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
  exact continuous_const.mul (Complex.continuous_exp.comp (h1.mul continuous_const))

theorem chim_norm_ccwLoop_one (s : ℝ) : ‖ccwLoop 1 s‖ = 1 := by
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [Complex.norm_exp_ofReal_mul_I]

theorem chim_ccwLoop_periodic : Function.Periodic (ccwLoop 1) 1 := by
  intro t
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem chim_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Differentiable ℝ f) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (a b : E) : ‖f a - f b‖ ≤ C * ‖a - b‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x) (fun x _ => hC x) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)

/-- the chart `v ↦ x + v + F(x+v) - F x - DF(x) v` has derivative the identity at `0` -/
theorem chim_fderiv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → E)
    (hFd : Differentiable ℝ F) (x : E) :
    fderiv ℝ (fun v : E => x + v + (F (x + v) - F x - fderiv ℝ F x v)) 0 =
      ContinuousLinearMap.id ℝ E := by
  have hFz : HasFDerivAt F (fderiv ℝ F x) (x + 0) := by
    simpa using (hFd x).hasFDerivAt
  have hlin : HasFDerivAt (fun v : E => x + v) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).const_add x
  have h := hlin.add (((hFz.comp (0 : E) hlin).sub_const (F x)).sub
    (fderiv ℝ F x).hasFDerivAt)
  have hfd : fderiv ℝ (fun v : E => x + v + (F (x + v) - F x - fderiv ℝ F x v)) 0 =
      ContinuousLinearMap.id ℝ E + ((fderiv ℝ F x).comp
        (ContinuousLinearMap.id ℝ E) - fderiv ℝ F x) := h.fderiv
  rw [hfd]
  ext w
  simp

/-- quadratic bound for the nonlinear part of the chart -/
theorem chim_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → E)
    (hF : ContDiff ℝ ∞ F) {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ M) (x v v' : E) :
    ‖(x + v' + (F (x + v') - F x - fderiv ℝ F x v')) - (x + v + (F (x + v) - F x -
      fderiv ℝ F x v)) - (v' - v)‖ ≤ M * (‖v‖ + ‖v'‖) * ‖v' - v‖ := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hF1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) le_rfl
  have hDFd : Differentiable ℝ (fderiv ℝ F) := hF1.differentiable (by simp)
  set g : E → E := fun s => F (x + s) - fderiv ℝ F x s with hg
  have hgd : ∀ s, HasFDerivAt g (fderiv ℝ F (x + s) - fderiv ℝ F x) s := by
    intro s
    have h1 : HasFDerivAt (fun s => F (x + s)) (fderiv ℝ F (x + s)) s := by
      have h0 := (hFd (x + s)).hasFDerivAt.comp s ((hasFDerivAt_id s).const_add x)
      rwa [ContinuousLinearMap.comp_id] at h0
    exact h1.sub (fderiv ℝ F x).hasFDerivAt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hbd : ∀ s ∈ closedBall (0 : E) (‖v‖ + ‖v'‖), ‖fderiv ℝ g s‖ ≤ M * (‖v‖ + ‖v'‖) := by
    intro s hs
    rw [(hgd s).fderiv]
    have := chim_lip hDFd hM (x + s) x
    simp only [add_sub_cancel_left] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    simpa using hs
  have hmv := (convex_closedBall (0 : E) (‖v‖ + ‖v'‖)).norm_image_sub_le_of_norm_fderiv_le
    (fun s _ => (hgd s).differentiableAt) hbd
    (by simp [le_add_of_nonneg_right (norm_nonneg v')] : v ∈ closedBall (0 : E) (‖v‖ + ‖v'‖))
    (by simp [le_add_of_nonneg_left (norm_nonneg v)] : v' ∈ closedBall (0 : E) (‖v‖ + ‖v'‖))
  have heq : (x + v' + (F (x + v') - F x - fderiv ℝ F x v')) - (x + v + (F (x + v) - F x -
      fderiv ℝ F x v)) - (v' - v) = g v' - g v := by
    simp only [hg]; abel
  rw [heq]
  exact hmv

theorem chim_small {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ b / (2 * (a + 1))) : a * δ < b := by
  have h1 : (a + 1) * δ ≤ b / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδ
    linarith
  nlinarith

theorem chim_dbound {L Mu δ K M₂ nh A B : ℝ} (hL : 0 ≤ L) (hMu : 0 ≤ Mu) (hδ : 0 ≤ δ)
    (hM₂ : 0 ≤ M₂) (hnh : 0 ≤ nh) (hK : K = M₂ + L * (Mu + 1)) (hA0 : 0 ≤ A) (hA : A ≤ δ)
    (hB0 : 0 ≤ B) (hB : B ≤ Mu * nh) (C : ℝ) (hC : C ≤ δ * nh) :
    L * (A * B + C) ≤ K * δ * nh := by
  have h1 : A * B ≤ δ * (Mu * nh) := mul_le_mul hA hB hB0 hδ
  have h2 : L * (A * B + C) ≤ L * (δ * (Mu * nh) + δ * nh) :=
    mul_le_mul_of_nonneg_left (by linarith) hL
  have h3 : 0 ≤ M₂ * δ * nh := by positivity
  rw [hK]
  nlinarith

theorem exists_boundary_chart_inverse_of_isEmbeddedHoloDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ (r K δ₀ : ℝ) (Φ : ℂ × V 1 → V 1), 0 < r ∧ 0 ≤ K ∧ 0 < δ₀ ∧ K * δ₀ < r ∧
      ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
        fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v ∈ ball (0 : V 1) r, ∀ v' ∈ ball (0 : V 1) r,
        ‖Φ (z, v') - Φ (z, v) - (v' - v)‖ ≤ K * (‖v‖ + ‖v'‖) * ‖v' - v‖) ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ w : ℂ → V 1, ContDiffOn ℝ ∞ w (closedBall 0 1) →
        (∀ t, w (ccwLoop 1 t) ∈ e '' ball 0 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u₀ z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ) →
        ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
          (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, w z = Φ (z, ξ z) ∧ ‖ξ z‖ ≤ K * δ ∧
            ‖fderivWithin ℝ ξ (closedBall 0 1) z‖ ≤ K * δ := by
  obtain ⟨heC, hρ, -, hinjρ, hdinjρ⟩ := he
  have hu₀s : ContDiffOn ℝ ∞ u₀ (closedBall 0 1) := by
    have := hu₀.1.2.1; simpa using this
  set ρ₁ := (1 + ρ) / 2 with hρ₁
  have hρ₁1 : 1 < ρ₁ := by rw [hρ₁]; linarith
  have hρ₁ρ : closedBall (0 : ℂ) ρ₁ ⊆ ball 0 ρ :=
    closedBall_subset_ball (by rw [hρ₁]; linarith)
  obtain ⟨p, hp, hpc, hpe⟩ := exists_contDiff_hasCompactSupport_leftInverse_of_injOn e heC
    (closedBall 0 ρ₁) (isCompact_closedBall 0 ρ₁) (hinjρ.mono hρ₁ρ)
    (fun c hc => hdinjρ c (hρ₁ρ hc))
  have hpd : Differentiable ℝ p := hp.differentiable (by simp)
  have hed : Differentiable ℝ e := heC.differentiable (by simp)
  have hpe' : ∀ c ∈ ball (0 : ℂ) ρ₁, ∀ w : ℂ, fderiv ℝ p (e c) (fderiv ℝ e c w) = w := by
    intro c hc w
    have hev : (p ∘ e) =ᶠ[𝓝 c] id := by
      filter_upwards [isOpen_ball.mem_nhds hc] with x hx
      exact hpe x (ball_subset_closedBall hx)
    have h1 : fderiv ℝ (p ∘ e) c = ContinuousLinearMap.id ℝ ℂ := by
      rw [hev.fderiv_eq, fderiv_id]
    rw [fderiv_comp c (hpd (e c)) (hed c)] at h1
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h1
    simpa using this
  set F : V 1 → V 1 := fun y => e (p y) - e 0 with hFdef
  have hF : ContDiff ℝ ∞ F := (heC.comp hp).sub contDiff_const
  have hFc : HasCompactSupport F := by
    have := hpc.comp_left (g := fun c => e c - e 0) (by simp)
    exact this
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hDF : ∀ c ∈ ball (0 : ℂ) ρ₁, ∀ w : ℂ,
      fderiv ℝ F (e c) (fderiv ℝ e c w) = fderiv ℝ e c w := by
    intro c hc w
    have h1 : fderiv ℝ F (e c) = (fderiv ℝ e (p (e c))).comp (fderiv ℝ p (e c)) := by
      rw [hFdef, fderiv_sub_const]
      exact fderiv_comp (e c) (hed (p (e c))) (hpd (e c))
    rw [h1, ContinuousLinearMap.comp_apply, hpe' c hc w, hpe c (ball_subset_closedBall hc)]
  -- bounds
  obtain ⟨Mp₀, hMp₀⟩ := (hp.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hpc.fderiv (𝕜 := ℝ))
  set Mp := max Mp₀ 0
  have hMp : 0 ≤ Mp := le_max_right _ _
  have hMpb : ∀ y, ‖fderiv ℝ p y‖ ≤ Mp := fun y => (hMp₀ y).trans (le_max_left _ _)
  have hF2 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) le_rfl
  obtain ⟨M₂₀, hM₂₀⟩ := (hF2.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hFc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  set M₂ := max M₂₀ 0
  have hM₂ : 0 ≤ M₂ := le_max_right _ _
  have hM₂b : ∀ y, ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ M₂ := fun y => (hM₂₀ y).trans (le_max_left _ _)
  have huD : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  obtain ⟨Mu₀, hMu₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hu₀s.continuousOn_fderivWithin huD (by simp))
  set Mu := max Mu₀ 0
  have hMu : 0 ≤ Mu := le_max_right _ _
  have hMub : ∀ z ∈ closedBall (0 : ℂ) 1, ‖fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ Mu :=
    fun z hz => (hMu₀ z hz).trans (le_max_left _ _)
  -- the boundary curve
  have hloopmem : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall, dist_zero_right, chim_norm_ccwLoop_one]
  have hc₀p : ∀ t, c₀ t = p (u₀ (ccwLoop 1 t)) := by
    intro t
    rw [(hc₀.1 t).2, hpe _ (ball_subset_closedBall
      (ball_subset_ball hρ₁1.le (hc₀.1 t).1))]
  have hc₀cont : Continuous c₀ := by
    have : c₀ = fun t => p (u₀ (ccwLoop 1 t)) := funext hc₀p
    rw [this]
    exact hp.continuous.comp (hu₀s.continuousOn.comp_continuous chim_ccwLoop_continuous hloopmem)
  have hc₀per : Function.Periodic c₀ 1 := by
    intro t; rw [hc₀p, hc₀p, chim_ccwLoop_periodic t]
  have hcpt : IsCompact (Set.range c₀) := hc₀per.compact_of_continuous one_ne_zero hc₀cont
  obtain ⟨Me₀, hMe₀⟩ := hcpt.exists_bound_of_continuousOn
    (heC.continuous_fderiv (by simp)).continuousOn
  set Me := max Me₀ 0
  have hMe : 0 ≤ Me := le_max_right _ _
  have hMeb : ∀ t, ‖fderiv ℝ e (c₀ t)‖ ≤ Me :=
    fun t => (hMe₀ _ ⟨t, rfl⟩).trans (le_max_left _ _)
  -- first inverse: the chart in the fibre variable
  set Θ₁ : V 1 × V 1 → V 1 := fun q => q.1 + q.2 + (F (q.1 + q.2) - F q.1 - fderiv ℝ F q.1 q.2)
    with hΘ₁
  have hΘ₁c : ContDiff ℝ ∞ Θ₁ := by
    have hDF' : ContDiff ℝ ∞ (fderiv ℝ F) := hF2
    exact (contDiff_fst.add contDiff_snd).add (((hF.comp (contDiff_fst.add contDiff_snd)).sub
      (hF.comp contDiff_fst)).sub ((hDF'.comp contDiff_fst).clm_apply contDiff_snd))
  obtain ⟨r₁, η₁, L₁, ψ₁, W₁, hr₁, hη₁, hL₁, hW₁, hψ₁, hψ₁a, hψ₁u⟩ :=
    exists_contDiffOn_paramInverse_of_bijective_fderiv Θ₁ hΘ₁c (u₀ '' closedBall 0 1)
      ((isCompact_closedBall 0 1).image_of_continuousOn hu₀s.continuousOn) Set.univ isOpen_univ
      (Set.subset_univ _) (fun x _ => by simp [hΘ₁])
      (fun x _ => by
        have : (fun v => Θ₁ (x, v)) =
            fun v : V 1 => x + v + (F (x + v) - F x - fderiv ℝ F x v) := rfl
        rw [this, chim_fderiv_zero F hFd x]
        exact Function.bijective_id)
  -- second inverse: tangent vectors to the boundary surface
  set Θ₂ : ℂ × ℂ → ℂ := fun q => p (e q.1 + fderiv ℝ e q.1 q.2) with hΘ₂
  have hΘ₂c : ContDiff ℝ ∞ Θ₂ :=
    hp.comp ((heC.comp contDiff_fst).add
      (((heC.fderiv_right (m := ∞) le_rfl).comp contDiff_fst).clm_apply contDiff_snd))
  have hrange : Set.range c₀ ⊆ ball (0 : ℂ) ρ₁ := by
    rintro _ ⟨t, rfl⟩; exact ball_subset_ball hρ₁1.le (hc₀.1 t).1
  obtain ⟨r₂, η₂, L₂, ψ₂, W₂, hr₂, hη₂, hL₂, hW₂, hψ₂, hψ₂a, hψ₂u⟩ :=
    exists_contDiffOn_paramInverse_of_bijective_fderiv Θ₂ hΘ₂c (Set.range c₀) hcpt
      (ball 0 ρ₁) isOpen_ball hrange
      (fun c hc => by simp [hΘ₂, hpe c (ball_subset_closedBall hc)])
      (fun c hc => by
        have hcb := hrange hc
        have hlin : HasFDerivAt (fun a : ℂ => e c + fderiv ℝ e c a) (fderiv ℝ e c) 0 :=
          (fderiv ℝ e c).hasFDerivAt.const_add (e c)
        have hpp : HasFDerivAt p (fderiv ℝ p (e c)) (e c + fderiv ℝ e c 0) := by
          simpa using (hpd (e c)).hasFDerivAt
        have h := hpp.comp (0 : ℂ) hlin
        have : (fun a => Θ₂ (c, a)) = p ∘ (fun a : ℂ => e c + fderiv ℝ e c a) := rfl
        rw [this, h.fderiv]
        have hid : (fderiv ℝ p (e c)).comp (fderiv ℝ e c) = ContinuousLinearMap.id ℝ ℂ := by
          ext1 w; simp [hpe' c hcb w]
        rw [hid]
        exact Function.bijective_id)
  -- constants
  set K := M₂ + L₁ * (Mu + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  set A₄ := Me * (L₂ * Mp) with hA₄
  have hA₄0 : 0 ≤ A₄ := by positivity
  set δ₀ := min (η₁ / 2) (min (η₂ / (2 * (Mp + 1))) (r₁ / (2 * (A₄ + 1)))) with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  have hδ₀1 : δ₀ < η₁ := (min_le_left _ _).trans_lt (by linarith)
  have hδ₀2 : δ₀ ≤ η₂ / (2 * (Mp + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀3 : δ₀ ≤ r₁ / (2 * (A₄ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨K * δ₀ + 1, K, δ₀, fun q => Θ₁ (u₀ q.1, q.2), by positivity, hK0, hδ₀0,
    by linarith, ?_, ?_, ?_, ?_⟩
  · exact hΘ₁c.comp_contDiffOn ((hu₀s.comp contDiffOn_fst (fun q hq => hq.1)).prodMk
      contDiffOn_snd)
  · intro z _
    refine ⟨by simp [hΘ₁], ?_⟩
    exact chim_fderiv_zero F hFd (u₀ z)
  · intro z _ v _ v' _
    have := chim_quad F hF hM₂b (u₀ z) v v'
    refine this.trans ?_
    have hK2 : M₂ ≤ K := by rw [hK]; nlinarith [mul_nonneg hL₁ (by linarith : (0:ℝ) ≤ Mu + 1)]
    gcongr
  · intro δ hδ hδδ₀ w hw hwb hwc
    have hδη₁ : δ < η₁ := lt_of_le_of_lt hδδ₀ hδ₀1
    have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, u₀ z ∈ u₀ '' closedBall 0 1 :=
      fun z hz => ⟨z, hz, rfl⟩
    have hP : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u₀ z‖ < η₁ :=
      fun z hz => lt_of_le_of_lt (hwc z hz).1 hδη₁
    refine ⟨fun z => ψ₁ (u₀ z, w z), ?_, ?_, ?_⟩
    · exact hψ₁.comp (hu₀s.prodMk hw) (fun z hz => (hψ₁a _ (hmem z hz) _ (hP z hz)).1)
    · intro t
      set z := ccwLoop 1 t
      have hz := hloopmem t
      obtain ⟨c, hc, hwz⟩ := hwb t
      have hct : c₀ t ∈ ball (0 : ℂ) ρ₁ := hrange ⟨t, rfl⟩
      have hy : u₀ z = e (c₀ t) := (hc₀.1 t).2
      have hcp : c = p (w z) := by
        rw [← hwz, hpe c (ball_subset_closedBall (ball_subset_ball hρ₁1.le hc))]
      have hcc : ‖c - c₀ t‖ ≤ Mp * δ := by
        rw [hcp, hc₀p t]
        exact (chim_lip hpd hMpb (w z) (u₀ z)).trans
          (mul_le_mul_of_nonneg_left (hwc z hz).1 hMp)
      have hcη : ‖c - c₀ t‖ < η₂ :=
        lt_of_le_of_lt hcc (chim_small hMp hη₂ hδ (hδδ₀.trans hδ₀2))
      obtain ⟨-, hΘa, hψa, -⟩ := hψ₂a (c₀ t) ⟨t, rfl⟩ c hcη
      set a := ψ₂ (c₀ t, c)
      set v := fderiv ℝ e (c₀ t) a
      have hv : ‖v‖ < r₁ := by
        have h1 : ‖v‖ ≤ Me * ‖a‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hMeb t) (norm_nonneg _))
        have h2 : ‖a‖ ≤ L₂ * (Mp * δ) := hψa.trans (mul_le_mul_of_nonneg_left hcc hL₂)
        have h3 : A₄ * δ < r₁ := chim_small hA₄0 hr₁ hδ (hδδ₀.trans hδ₀3)
        calc ‖v‖ ≤ Me * ‖a‖ := h1
          _ ≤ Me * (L₂ * (Mp * δ)) := mul_le_mul_of_nonneg_left h2 hMe
          _ = A₄ * δ := by rw [hA₄]; ring
          _ < r₁ := h3
      have hΘv : Θ₁ (u₀ z, v) = w z := by
        show u₀ z + v + (F (u₀ z + v) - F (u₀ z) - fderiv ℝ F (u₀ z) v) = w z
        rw [hy, hDF _ hct a]
        have : p (e (c₀ t) + v) = c := hΘa
        simp only [hFdef, hpe _ (ball_subset_closedBall hct), this, hwz]
        abel
      have := hψ₁u (u₀ z) (hmem z hz) v hv
      rw [hΘv] at this
      exact ⟨a, this.symm⟩
    · intro z hz
      obtain ⟨hWz, hΘz, hψz, hDψ⟩ := hψ₁a _ (hmem z hz) _ (hP z hz)
      refine ⟨hΘz.symm, ?_, ?_⟩
      · refine hψz.trans ?_
        have hK1 : L₁ ≤ K := by rw [hK]; nlinarith [mul_nonneg hL₁ hMu]
        exact mul_le_mul hK1 (hwc z hz).1 (norm_nonneg _) hK0
      · have hdψ : HasFDerivAt ψ₁ (fderiv ℝ ψ₁ (u₀ z, w z)) (u₀ z, w z) :=
          ((hψ₁.differentiableOn (by simp)).differentiableAt
            (hW₁.mem_nhds hWz)).hasFDerivAt
        have hu₁ : HasFDerivWithinAt u₀ (fderivWithin ℝ u₀ (closedBall 0 1) z)
            (closedBall 0 1) z :=
          ((hu₀s.differentiableOn (by simp)) z hz).hasFDerivWithinAt
        have hw₁ : HasFDerivWithinAt w (fderivWithin ℝ w (closedBall 0 1) z)
            (closedBall 0 1) z :=
          ((hw.differentiableOn (by simp)) z hz).hasFDerivWithinAt
        have hcomp := hdψ.comp_hasFDerivWithinAt z (hu₁.prodMk hw₁)
        have hfw := hcomp.fderivWithin (huD z hz)
        rw [show (fun z => ψ₁ (u₀ z, w z)) = ψ₁ ∘ (fun x => (u₀ x, w x)) from rfl, hfw]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun h => ?_)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
        refine (hDψ _ _).trans ?_
        have hB : ‖fderivWithin ℝ u₀ (closedBall 0 1) z h‖ ≤ Mu * ‖h‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hMub z hz) (norm_nonneg _))
        have hC : ‖fderivWithin ℝ w (closedBall 0 1) z h - fderivWithin ℝ u₀ (closedBall 0 1) z h‖
            ≤ δ * ‖h‖ := by
          rw [← ContinuousLinearMap.sub_apply]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hwc z hz).2 (norm_nonneg _))
        exact chim_dbound hL₁ hMu hδ hM₂ (norm_nonneg h) hK (norm_nonneg _) (hwc z hz).1
          (norm_nonneg _) hB _ hC

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ (r K δ₀ : ℝ) (Φ : ℂ × V 1 → V 1), 0 < r ∧ 0 ≤ K ∧ 0 < δ₀ ∧ K * δ₀ < r ∧
      ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
        fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v ∈ ball (0 : V 1) r, ∀ v' ∈ ball (0 : V 1) r,
        ‖Φ (z, v') - Φ (z, v) - (v' - v)‖ ≤ K * (‖v‖ + ‖v'‖) * ‖v' - v‖) ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ w : ℂ → V 1, ContDiffOn ℝ ∞ w (closedBall 0 1) →
        (∀ t, w (ccwLoop 1 t) ∈ e '' ball 0 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u₀ z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ) →
        ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
          (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, w z = Φ (z, ξ z) ∧ ‖ξ z‖ ≤ K * δ ∧
            ‖fderivWithin ℝ ξ (closedBall 0 1) z‖ ≤ K * δ :=
  exists_boundary_chart_inverse_of_isEmbeddedHoloDisk_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
