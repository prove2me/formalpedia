-- Prove2me | solution 1 for HessianDamping.DINSC.lyap_deriv_ineq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:24:18.014196+00:00
-- url     : https://prove2.me/submissions/24c751b4-f58a-483e-bcfe-4a07b73e0b99

import Definitions.hex_66.hex_43.Def_HessianDamping_DINSC_Setting
import Theorems.hex_19.hex_0d.Thm_HessianDamping_DINSC_strong_convexity_ineq

set_option autoImplicit false
set_option maxHeartbeats 800000

open Set
open scoped InnerProductSpace
open HessianDamping.DINSC

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (hfconv : ConvexOn ℝ Set.univ f) (hfC2 : ContDiff ℝ 2 f)
    (μ : ℝ) (hμ : 0 < μ) (hsc : IsStronglyConvex f μ)
    (xstar : H) (hxstar : ∀ y, f xstar ≤ f y)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (β : ℝ)
    (x xd xdd : ℝ → H) (hx : IsSolution19 f μ β t₀ x xd xdd) :
    ∀ t ∈ Ici t₀, ∃ E' : ℝ, HasDerivWithinAt (lyap f μ β xstar x xd) E' (Ici t₀) t ∧
      E' + Real.sqrt μ * (lyap f μ β xstar x xd t + 1 / 2 * ‖xd t‖ ^ 2
        + (β / Real.sqrt μ - β ^ 2 / 2) * ‖gradient f (x t)‖ ^ 2
        - β * Real.sqrt μ * inner ℝ (x t - xstar) (gradient f (x t))) ≤ 0 := by
  have hf : Differentiable ℝ f := hfC2.differentiable (by norm_num)
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hfC2.fderiv_right (by norm_num)
  have hg : Differentiable ℝ (gradient f) := by
    change Differentiable ℝ (fun u => (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f u))
    exact (InnerProductSpace.toDual ℝ H).symm.differentiable.comp
      (hfd.differentiable (by norm_num))
  intro t ht
  obtain ⟨hxt, hxdt, hode⟩ := hx t ht
  let r : ℝ := Real.sqrt μ
  let z : H := x t - xstar
  let v : H := xd t
  let g : H := gradient f (x t)
  let q : H := r • z + v + β • g
  have hr : 0 < r := Real.sqrt_pos.2 hμ
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr2 : r ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
  have hfx : HasDerivWithinAt (fun u => f (x u) - f xstar)
      (inner ℝ g v) (Ici t₀) t := by
    simpa only [Function.comp_apply, inner_gradient_left, g, v] using
      ((hf (x t)).hasFDerivAt.comp_hasDerivWithinAt t hxt).sub_const (f xstar)
  have hgxt : HasDerivWithinAt (fun u => gradient f (x u))
      ((fderiv ℝ (gradient f) (x t)) (xd t)) (Ici t₀) t :=
    (hg (x t)).hasFDerivAt.comp_hasDerivWithinAt t hxt
  have hvec : r • xd t + xdd t + β • ((fderiv ℝ (gradient f) (x t)) (xd t)) =
      -(r • v) - g := by
    calc
      _ = (xdd t + (2 * r) • xd t +
          β • ((fderiv ℝ (gradient f) (x t)) (xd t)) + g) - r • xd t - g := by
        simp only [two_mul, add_smul]
        abel
      _ = -(r • v) - g := by
        rw [show xdd t + (2 * r) • xd t +
            β • ((fderiv ℝ (gradient f) (x t)) (xd t)) + g = 0 from hode]
        simp only [zero_sub, v]
  have hq : HasDerivWithinAt
      (fun u => r • (x u - xstar) + xd u + β • gradient f (x u))
      (-(r • v) - g) (Ici t₀) t := by
    have hq0 := (((hxt.sub_const xstar).const_smul r).add hxdt).add (hgxt.const_smul β)
    rw [hvec] at hq0
    exact hq0
  have hE : HasDerivWithinAt (lyap f μ β xstar x xd)
      (inner ℝ g v + inner ℝ q (-(r • v) - g)) (Ici t₀) t := by
    convert! hfx.add (hq.norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;>
      first | rfl | ring
  refine ⟨inner ℝ g v + inner ℝ q (-(r • v) - g), hE, ?_⟩
  have hscx := strong_convexity_ineq f hfconv hfC2 μ hμ hsc xstar hxstar (x t)
  have hc : f (x t) - f xstar + μ / 2 * ‖z‖ ^ 2 - inner ℝ g z ≤ 0 := by
    dsimp [z, g]
    linarith [hscx]
  change (inner ℝ g v + inner ℝ q (-(r • v) - g)) +
    r * (f (x t) - f xstar + 1 / 2 * ‖q‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2 +
      (β / r - β ^ 2 / 2) * ‖g‖ ^ 2 - β * r * inner ℝ z g) ≤ 0
  calc
    _ = r * (f (x t) - f xstar + μ / 2 * ‖z‖ ^ 2 - inner ℝ g z) := by
      dsimp only [q]
      simp only [norm_add_sq_real, inner_add_left, inner_sub_right, inner_neg_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm z g, real_inner_comm v g]
      rw [← hr2]
      field_simp [hr0]
      <;> ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr) hc
