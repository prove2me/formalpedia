-- Prove2me | solution 1 for HessianDamping.DINSC.theorem_7_beta_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:36.979155+00:00
-- url     : https://prove2.me/submissions/2f5c341f-335e-443c-996c-6d11af8e8371

import Theorems.hex_1a.hex_dc.Thm_HessianDamping_DINSC_lyap_deriv_ineq

set_option autoImplicit false
open Set Filter HessianDamping.DINSC
open scoped Topology

private theorem exponential_comparison (E : ℝ → ℝ) (c a : ℝ)
    (hE : ∀ t ∈ Ici a, ∃ d : ℝ,
      HasDerivWithinAt E d (Ici a) t ∧ d + c * E t ≤ 0) :
    ∀ t ∈ Ici a, E t ≤ E a * Real.exp (-c * (t - a)) := by
  let F : ℝ → ℝ := fun t => E t * Real.exp (c * (t - a))
  have hF : ∀ t ∈ Ici a, ∃ d : ℝ,
      HasDerivWithinAt F d (Ici a) t ∧ d ≤ 0 := by
    intro t ht
    obtain ⟨d, hd, hb⟩ := hE t ht
    have he : HasDerivAt (fun s : ℝ => Real.exp (c * (s - a)))
        (c * Real.exp (c * (t - a))) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).sub_const a).const_mul c).exp
    refine ⟨d * Real.exp (c * (t - a)) +
      E t * (c * Real.exp (c * (t - a))), hd.mul he.hasDerivWithinAt, ?_⟩
    calc
      d * Real.exp (c * (t - a)) + E t * (c * Real.exp (c * (t - a)))
          = (d + c * E t) * Real.exp (c * (t - a)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (Real.exp_nonneg _)
  have hanti : AntitoneOn F (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · intro t ht
      obtain ⟨d, hd, _⟩ := hF t ht
      exact hd.continuousWithinAt
    · intro t ht
      obtain ⟨d, hd, _⟩ := hF t (interior_subset ht)
      exact (hd.mono interior_subset).differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, hb⟩ := hF t (interior_subset ht)
      have hlt : a < t := by simpa only [interior_Ici, mem_Ioi] using ht
      rw [(hd.hasDerivAt (Ici_mem_nhds hlt)).deriv]
      exact hb
  intro t ht
  have h := hanti self_mem_Ici ht ht
  simp only [F, sub_self, mul_zero, Real.exp_zero, mul_one] at h
  have he : Real.exp (c * (t - a)) * Real.exp (-c * (t - a)) = 1 := by
    rw [← Real.exp_add]
    have hz : c * (t - a) + -c * (t - a) = 0 := by ring
    rw [hz, Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-c * (t - a)))
  simpa only [mul_assoc, he, mul_one] using hm

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (hfconv : ConvexOn ℝ Set.univ f) (hfC2 : ContDiff ℝ 2 f)
    (μ : ℝ) (hμ : 0 < μ) (hsc : IsStronglyConvex f μ)
    (xstar : H) (hxstar : ∀ y, f xstar ≤ f y)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (x xd xdd : ℝ → H) (hx : IsSolution19 f μ 0 t₀ x xd xdd) :
    (fun t : ℝ => f (x t) - f xstar) =O[Filter.atTop]
      (fun t : ℝ => Real.exp (-(Real.sqrt μ) * t)) := by
  let E : ℝ → ℝ := lyap f μ 0 xstar x xd
  have hgap (t : ℝ) : 0 ≤ f (x t) - f xstar := sub_nonneg.mpr (hxstar (x t))
  have hgap_le (t : ℝ) : f (x t) - f xstar ≤ E t := by
    dsimp only [E, lyap]
    nlinarith [sq_nonneg ‖Real.sqrt μ • (x t - xstar) + xd t + 0 • gradient f (x t)‖]
  have hdecay : ∀ t ∈ Ici t₀,
      E t ≤ E t₀ * Real.exp (-Real.sqrt μ * (t - t₀)) := by
    apply exponential_comparison
    intro t ht
    obtain ⟨d, hd, hb⟩ := HessianDamping.DINSC.lyap_deriv_ineq
      f hfconv hfC2 μ hμ hsc xstar hxstar t₀ ht₀ 0 x xd xdd hx t ht
    refine ⟨d, hd, ?_⟩
    simp only [zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
      sub_zero, add_zero] at hb
    have hvel : 0 ≤ Real.sqrt μ * (1 / 2 * ‖xd t‖ ^ 2) := by positivity
    dsimp only [E]
    nlinarith
  refine Asymptotics.IsBigO.of_bound (E t₀ * Real.exp (Real.sqrt μ * t₀)) ?_
  filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
  have hbound := (hgap_le t).trans (hdecay t ht)
  have heq : E t₀ * Real.exp (-Real.sqrt μ * (t - t₀)) =
      (E t₀ * Real.exp (Real.sqrt μ * t₀)) * Real.exp (-Real.sqrt μ * t) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq] at hbound
  simpa only [Real.norm_of_nonneg (hgap t), Real.norm_of_nonneg (Real.exp_nonneg _)]
    using hbound
