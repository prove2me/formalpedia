-- Prove2me | solution 1 for NAGFlow.Flow.remark_3_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:22.785943+00:00
-- url     : https://prove2.me/submissions/4d1d3d4c-23a8-42b9-8bd5-a5358e2d5c2a

import Mathlib
import Definitions.hex_44.hex_c2.Def_NAGFlow_Flow_Setting

open Set NAGFlow.Flow
open scoped InnerProductSpace

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ : ℝ) (hf : NAGFlow.PredCorr.IsS1 f gradf μ)
    (γ γ' : ℝ → ℝ) (hγpos : ∀ t, 0 ≤ t → 0 < γ t)
    (hγderiv : ∀ t, 0 ≤ t → HasDerivWithinAt γ (γ' t) (Ici 0) t)
    (hγle : ∀ t, 0 ≤ t → γ' t ≤ μ - γ t)
    (xstar : V) (hxstar : ∀ y, f xstar ≤ f y) (x₀ v₀ : V) (x v : ℝ → V)
    (hsol : IsSys56 f gradf μ γ x₀ v₀ x v) (t : ℝ) (ht : 0 ≤ t) :
    ∃ dL : ℝ, HasDerivWithinAt (lyapFlow f xstar γ x v) dL (Ici 0) t ∧
      dL ≤ μ / 2 * ‖x t - xstar‖ ^ 2 - ⟪gradf (x t), x t - xstar⟫_ℝ
        - γ t / 2 * ‖v t - xstar‖ ^ 2 - μ / 2 * ‖dI x t‖ ^ 2 ∧
      dL ≤ -lyapFlow f xstar γ x v t - μ / 2 * ‖dI x t‖ ^ 2 := by
  have hx : HasDerivWithinAt x (dI x t) (Ici 0) t :=
    (hsol.contDiff_x.differentiableOn_one t ht).hasDerivWithinAt
  have hv : HasDerivWithinAt v (dI v t) (Ici 0) t :=
    (hsol.contDiff_v.differentiableOn_one t ht).hasDerivWithinAt
  have hfx : HasDerivWithinAt (fun s => f (x s)) ⟪gradf (x t), dI x t⟫_ℝ (Ici 0) t :=
    (hf.hasGrad (x t)).hasFDerivAt.comp_hasDerivWithinAt t hx
  let dL := ⟪gradf (x t), dI x t⟫_ℝ +
    (γ' t / 2 * ‖v t - xstar‖ ^ 2 + γ t / 2 * (2 * ⟪v t - xstar, dI v t⟫_ℝ))
  have hdL : HasDerivWithinAt (lyapFlow f xstar γ x v) dL (Ici 0) t :=
    (hfx.sub_const (f xstar)).add
      (((hγderiv t ht).div_const 2).mul (hv.sub_const xstar).norm_sq)
  have hbound : dL ≤ μ / 2 * ‖x t - xstar‖ ^ 2 - ⟪gradf (x t), x t - xstar⟫_ℝ
      - γ t / 2 * ‖v t - xstar‖ ^ 2 - μ / 2 * ‖dI x t‖ ^ 2 := by
    have hvel : γ t * ⟪v t - xstar, dI v t⟫_ℝ =
        μ * ⟪v t - xstar, x t - v t⟫_ℝ - ⟪gradf (x t), v t - xstar⟫_ℝ := by
      rw [← real_inner_smul_right, hsol.eq_v t ht, inner_sub_right,
        real_inner_smul_right, real_inner_comm (gradf (x t))]
    have hgrad : ⟪gradf (x t), v t - x t⟫_ℝ =
        ⟪gradf (x t), v t - xstar⟫_ℝ - ⟪gradf (x t), x t - xstar⟫_ℝ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    have hnorm := norm_add_sq_real (v t - xstar) (x t - v t)
    rw [show v t - xstar + (x t - v t) = x t - xstar by abel,
      norm_sub_rev (x t) (v t)] at hnorm
    unfold dL
    rw [hsol.eq_x t ht, hgrad, hnorm]
    linarith only [hvel, mul_le_mul_of_nonneg_right (hγle t ht) (sq_nonneg ‖v t - xstar‖)]
  refine ⟨dL, hdL, hbound, hbound.trans ?_⟩
  have hconv := hf.mu_convex xstar (x t)
  rw [norm_sub_rev xstar (x t), ← neg_sub (x t) xstar, inner_neg_right] at hconv
  unfold lyapFlow
  linarith only [hconv]
