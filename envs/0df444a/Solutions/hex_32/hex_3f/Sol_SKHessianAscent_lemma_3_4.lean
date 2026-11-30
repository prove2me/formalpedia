-- Prove2me | solution 1 for SKHessianAscent.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T05:43:34.190593+00:00
-- url     : https://prove2.me/submissions/a2db99c1-1d98-413f-b7b4-bd709cf3c90c

import Mathlib

open scoped Topology

private lemma hadamard_mono {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : ContDiffOn ℝ 1 f Ω)
    (c : ℝ) (hD : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ f x v) v)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKΩ : K ⊆ Ω) (hKc : Convex ℝ K) :
    ∀ x ∈ K, ∀ y ∈ K, c * ‖y - x‖ ^ 2 ≤ inner ℝ (f y - f x) (y - x) := by
  intro x hx y hy
  let v : EuclideanSpace ℝ (Fin n) := y - x
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => x + t • v
  let φ : ℝ → ℝ := fun t => inner ℝ (f (γ t)) v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht => by
    have heq : γ t = (1 - t) • x + t • y := by
      dsimp [γ, v]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [heq]
    exact hKΩ (hKc hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring))
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
    have h2 : HasDerivAt (fun s : ℝ => x + s • v) ((1 : ℝ) • v) t := h1.const_add x
    simpa only [one_smul] using h2
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (inner ℝ (fderiv ℝ f (γ t) v) v) t := by
    intro t ht
    have hct : ContDiffAt ℝ 1 f (γ t) := hf.contDiffAt (hΩ.mem_nhds (hγ_mem t ht))
    have hfd : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      (hct.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) v) t :=
      hfd.comp_hasDerivAt t (hγ_deriv t)
    have hlin := (innerSL ℝ v).hasFDerivAt (x := f (γ t))
    have hcomp2 : HasDerivAt (fun s => (innerSL ℝ v) (f (γ s))) ((innerSL ℝ v) (fderiv ℝ f (γ t) v)) t :=
      hlin.comp_hasDerivAt t hcomp
    have hφ_eq : φ = fun s => (innerSL ℝ v) (f (γ s)) := by
      ext s
      simp [φ, innerSL_apply_apply, real_inner_comm]
    rw [hφ_eq, real_inner_comm v (fderiv ℝ f (γ t) v), ← innerSL_apply_apply (𝕜 := ℝ)]
    exact hcomp2
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope φ (fun t => inner ℝ (fderiv ℝ f (γ t) v) v) zero_lt_one hcont
      (fun t ht => hφ_deriv t ⟨ht.1.le, ht.2.le⟩)
  have hφ0 : φ 0 = inner ℝ (f x) v := by simp [φ, γ]
  have hφ1 : φ 1 = inner ℝ (f y) v := by simp [φ, γ, v]
  have hslope' : inner ℝ (f y - f x) v = inner ℝ (fderiv ℝ f (γ ξ) v) v := by
    rw [inner_sub_left, ← hφ1, ← hφ0]
    have := hslope.symm
    simpa using this
  rw [hslope']
  exact hD (γ ξ) (hγ_mem ξ ⟨hξ.1.le, hξ.2.le⟩) v

theorem solution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : ContDiffOn ℝ 1 f Ω)
    (c r : ℝ) (hc : 0 < c) (m₀ : EuclideanSpace ℝ (Fin n)) (hball : Metric.ball m₀ r ⊆ Ω)
    (hD : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ f x v) v) :
    Metric.ball (f m₀) (c * r) ⊆ f '' Ω ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ Ω → Convex ℝ K → Set.InjOn f K := by
  have hmono := hadamard_mono Ω hΩ f hf c hD
  have hinj : ∀ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ Ω → Convex ℝ K → Set.InjOn f K := by
    intro K hKΩ hKc x hx y hy hxy
    have h1 := hmono K hKΩ hKc x hx y hy
    rw [hxy, sub_self, inner_zero_left] at h1
    have hnorm : ‖y - x‖ ^ 2 ≤ 0 := by
      have : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
      nlinarith
    have hzero : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  refine ⟨?_, hinj⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hrpos : 0 < r := by
    have : 0 ≤ ‖y - f m₀‖ := norm_nonneg _
    nlinarith
  have hcoerc : ∀ x ∈ Metric.ball m₀ r, c * ‖x - m₀‖ ≤ ‖f x - f m₀‖ := by
    intro x hx
    have h1 := hmono (Metric.ball m₀ r) hball (convex_ball m₀ r) m₀
      (Metric.mem_ball_self hrpos) x hx
    have h2 : inner ℝ (f x - f m₀) (x - m₀) ≤ ‖f x - f m₀‖ * ‖x - m₀‖ :=
      real_inner_le_norm _ _
    have hle : c * ‖x - m₀‖ ^ 2 ≤ ‖f x - f m₀‖ * ‖x - m₀‖ := h1.trans h2
    rcases eq_or_lt_of_le (norm_nonneg (x - m₀)) with hx0 | hxpos
    · rw [← hx0, mul_zero]
      exact norm_nonneg _
    · have : c * ‖x - m₀‖ * ‖x - m₀‖ ≤ ‖f x - f m₀‖ * ‖x - m₀‖ := by linarith [show c * ‖x - m₀‖ ^ 2 = c * ‖x - m₀‖ * ‖x - m₀‖ by ring]
      exact le_of_mul_le_mul_right this hxpos
  have hopen : IsOpen (f '' Metric.ball m₀ r) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨x, hx, rfl⟩
    have hxΩ : x ∈ Ω := hball hx
    have hct : ContDiffAt ℝ 1 f x := hf.contDiffAt (hΩ.mem_nhds hxΩ)
    have hstrict : HasStrictFDerivAt f (fderiv ℝ f x) x := by
      have hfd : HasFDerivAt f (fderiv ℝ f x) x := (hct.differentiableAt one_ne_zero).hasFDerivAt
      exact hct.hasStrictFDerivAt' hfd one_ne_zero
    have hinj_lin : Function.Injective (fderiv ℝ f x) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 := hD x hxΩ v
      rw [hv, inner_zero_left] at h1
      by_contra hv0
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hpos : 0 < c * ‖v‖ ^ 2 := mul_pos hc (sq_pos_of_pos hvpos)
      linarith
    have hsurj : (fderiv ℝ f x).range = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj_lin)
    have hmap : Filter.map f (𝓝 x) = 𝓝 (f x) := hstrict.map_nhds_eq_of_surj hsurj
    rw [← hmap]
    exact Filter.image_mem_map (Metric.isOpen_ball.mem_nhds hx)
  let r' : ℝ := (‖y - f m₀‖ / c + r) / 2
  have hr'_lt : r' < r := by
    have : ‖y - f m₀‖ / c < r := (div_lt_iff₀ hc).mpr (by linarith)
    dsimp [r']
    linarith
  have hr'_gt : ‖y - f m₀‖ / c < r' := by
    have : ‖y - f m₀‖ / c < r := (div_lt_iff₀ hc).mpr (by linarith)
    dsimp [r']
    linarith
  have hclosed_sub : Metric.closedBall m₀ r' ⊆ Metric.ball m₀ r :=
    Metric.closedBall_subset_ball hr'_lt
  let seg : ℝ → EuclideanSpace ℝ (Fin n) := fun t => f m₀ + t • (y - f m₀)
  have hseg_cont : Continuous seg := by fun_prop
  let S : Set ℝ := seg ⁻¹' (f '' Metric.ball m₀ r)
  have hS_open : IsOpen S := hopen.preimage hseg_cont
  have hS_eq : S ∩ Set.Icc (0 : ℝ) 1 = (seg ⁻¹' (f '' Metric.closedBall m₀ r')) ∩ Set.Icc (0 : ℝ) 1 := by
    ext t
    refine ⟨fun ⟨⟨x, hx, hfx⟩, ht⟩ => ⟨⟨x, ?_, hfx⟩, ht⟩,
      fun ⟨⟨x, hx, hfx⟩, ht⟩ => ⟨⟨x, hclosed_sub hx, hfx⟩, ht⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := hcoerc x hx
    have hseg_norm : ‖f x - f m₀‖ ≤ ‖y - f m₀‖ := by
      have heq : f x - f m₀ = t • (y - f m₀) := by
        have := hfx.symm
        dsimp [seg] at this
        rw [← this]
        abel
      rw [heq, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have h2 : c * ‖x - m₀‖ < c * r' := by
      calc c * ‖x - m₀‖ ≤ ‖f x - f m₀‖ := h1
        _ ≤ ‖y - f m₀‖ := hseg_norm
        _ = c * (‖y - f m₀‖ / c) := (mul_div_cancel₀ _ hc.ne').symm
        _ < c * r' := mul_lt_mul_of_pos_left hr'_gt hc
    exact (lt_of_mul_lt_mul_left h2 hc.le).le
  have hS_closed : IsClosed (S ∩ Set.Icc (0 : ℝ) 1) := by
    rw [hS_eq]
    have hcomp : IsCompact (f '' Metric.closedBall m₀ r') :=
      (isCompact_closedBall m₀ r').image_of_continuousOn
        (hf.continuousOn.mono (hclosed_sub.trans hball))
    exact (hcomp.isClosed.preimage hseg_cont).inter isClosed_Icc
  have h0S : (0 : ℝ) ∈ S := ⟨m₀, Metric.mem_ball_self hrpos, by simp [seg]⟩
  let A : Set ℝ := S ∩ Set.Icc (0 : ℝ) 1
  have hA_ne : A.Nonempty := ⟨0, h0S, le_rfl, zero_le_one⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht => ht.2.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_mem : t₀ ∈ A := hS_closed.csSup_mem hA_ne hA_bdd
  have ht₀_one : t₀ = 1 := by
    by_contra hne
    have hlt1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2.2 hne
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hS_open t₀ ht₀_mem.1
    let t₁ : ℝ := min 1 (t₀ + δ / 2)
    have ht₁_gt : t₀ < t₁ := lt_min hlt1 (by linarith)
    have ht₁_mem_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.2.1.trans ht₁_gt.le, min_le_left _ _⟩
    have ht₁_S : t₁ ∈ S := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
      linarith
    have ht₁_le : t₁ ≤ t₀ := le_csSup hA_bdd ⟨ht₁_S, ht₁_mem_Icc⟩
    linarith
  have h1S : (1 : ℝ) ∈ S := by rw [← ht₀_one]; exact ht₀_mem.1
  rcases h1S with ⟨x, hx, hfx⟩
  refine ⟨x, hball hx, ?_⟩
  simpa [seg] using hfx
