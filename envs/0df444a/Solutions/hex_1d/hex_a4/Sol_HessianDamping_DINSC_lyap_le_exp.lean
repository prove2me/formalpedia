-- Prove2me | solution 1 for HessianDamping.DINSC.lyap_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:33.275315+00:00
-- url     : https://prove2.me/submissions/103d2979-cd78-47b6-a749-39fe465b76c6

import Theorems.hex_47.hex_d1.Thm_HessianDamping_DINSC_lyap_deriv_le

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
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (2 * Real.sqrt μ))
    (x xd xdd : ℝ → H) (hx : IsSolution19 f μ β t₀ x xd xdd) :
    ∀ t ∈ Ici t₀, lyap f μ β xstar x xd t ≤
      lyap f μ β xstar x xd t₀ * Real.exp (-(Real.sqrt μ / 2) * (t - t₀)) := by
  apply exponential_comparison
  intro t ht
  obtain ⟨d, hd, hb⟩ := HessianDamping.DINSC.lyap_deriv_le
    f hfconv hfC2 μ hμ hsc xstar hxstar t₀ ht₀ β hβ0 hβ x xd xdd hx t ht
  refine ⟨d, hd, ?_⟩
  have hn : 0 ≤ Real.sqrt μ / 2 * ‖xd t‖ ^ 2 := by positivity
  linarith
