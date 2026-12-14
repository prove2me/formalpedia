-- Prove2me | solution 1 for NAGFlow.Flow.eq_63
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:37.279765+00:00
-- url     : https://prove2.me/submissions/51192e15-e630-4ec0-8011-03685e8a19e8

import Mathlib
import Definitions.hex_44.hex_c2.Def_NAGFlow_Flow_Setting

open Set NAGFlow.Flow
open scoped InnerProductSpace

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ γ₀ : ℝ) (hf : NAGFlow.PredCorr.IsS1 f gradf μ) (hγ₀ : 0 < γ₀)
    (xstar : V) (hxstar : ∀ y, f xstar ≤ f y) (x₀ v₀ : V) (x v : ℝ → V)
    (hsol : IsSys56 f gradf μ (gammaFn μ γ₀) x₀ v₀ x v) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (lyapFlow f xstar (gammaFn μ γ₀) x v)
      (μ / 2 * ‖x t - xstar‖ ^ 2 - ⟪gradf (x t), x t - xstar⟫_ℝ
        - gammaFn μ γ₀ t / 2 * ‖v t - xstar‖ ^ 2 - μ / 2 * ‖dI x t‖ ^ 2) (Ici 0) t := by
  have hx : HasDerivWithinAt x (dI x t) (Ici 0) t :=
    (hsol.contDiff_x.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hv : HasDerivWithinAt v (dI v t) (Ici 0) t :=
    (hsol.contDiff_v.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hfx : HasDerivWithinAt (fun s => f (x s)) ⟪gradf (x t), dI x t⟫_ℝ (Ici 0) t :=
    (hf.hasGrad (x t)).hasFDerivAt.comp_hasDerivWithinAt t hx
  have hγ : HasDerivAt (gammaFn μ γ₀) (μ - gammaFn μ γ₀ t) t := by
    refine ((((hasDerivAt_id' t).neg.exp.const_mul (γ₀ - μ)).const_add μ).congr_deriv ?_)
    simp only [gammaFn, Pi.neg_apply]
    ring
  -- Pair the velocity equation with the displacement, keeping γ on the left.
  have hpair : gammaFn μ γ₀ t * ⟪v t - xstar, dI v t⟫_ℝ =
      μ * (⟪v t - xstar, x t - xstar⟫_ℝ - ‖v t - xstar‖ ^ 2)
        - ⟪gradf (x t), v t - xstar⟫_ℝ := by
    rw [← real_inner_smul_right, hsol.eq_v t ht, inner_sub_right, real_inner_smul_right,
      ← sub_sub_sub_cancel_right (x t) (v t) xstar, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm (gradf (x t))]
  refine ((hfx.sub_const (f xstar)).add
    ((hγ.hasDerivWithinAt.div_const 2).mul (hv.sub_const xstar).norm_sq)).congr_deriv ?_
  rw [hsol.eq_x t ht, ← sub_sub_sub_cancel_right (v t) (x t) xstar,
    inner_sub_right, norm_sub_sq_real (v t - xstar) (x t - xstar)]
  linear_combination hpair
