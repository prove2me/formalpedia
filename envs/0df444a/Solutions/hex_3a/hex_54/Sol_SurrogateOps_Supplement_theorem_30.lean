-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_30
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:43:30.962513+00:00
-- url     : https://prove2.me/submissions/c43a620f-83f9-4410-af69-5c079f4dedb5

import Mathlib
import Definitions.hex_46.hex_5a.Def_SurrogateOps_FunAccAt
import Definitions.hex_82.hex_a5.Def_SurrogateOps_FunAccNear
import Definitions.hex_6b.hex_bb.Def_SurrogateOps_Supplement_VecFunAccAt
import Definitions.hex_ad.hex_85.Def_SurrogateOps_Supplement_VecFunAccNear

open SurrogateOps
open SurrogateOps.Supplement

/-- **Theorem 30 (Function accuracy at/near `x0`), corrected.** Chen, Hare, Jarry-Bolduc, Error
Analysis of Surrogate Models Constructed through Operations on Sub-models, arXiv:2112.08411v1,
Theorem 30 and its proof, p.19 (standing assumptions of §5, p.18).
For `f₁ : ℝ^d → ℝ^m` in `C¹`, `f₂ : ℝ^m → ℝ`, `F = f₂ ∘ f₁`, `F̃_Δ = f̃_{2,Δ} ∘ f̃_{1,Δ}`,
`N^f_F = min{N^f_1, N^f_2}`, `N^f_1 > 0` and `{f̃_{2,Δ}} ⊆ C¹`:
(i) if `{f̃_{1,Δ}}` provides order-`N^f_1` function accuracy of `f₁` at `x0` with constant `κ^f_1`,
`{f̃_{2,Δ}}` provides order-`N^f_2` function accuracy of `f₂` at `f₁(x0)` with constant `κ^f_2`, and
`‖∇f̃_{2,Δ}‖ ≤ M_{∇f̃₂}` on the segment `[f₁(x0), f̃_{1,Δ}(x0)]`, then
`|F(x0) - F̃_Δ(x0)| ≤ K Δ^{N^f_F}`;
(ii) if `{f̃_{1,Δ}}` provides order-`N^f_1` function accuracy of `f₁` near `x0`,
`|f₂(f₁(x)) - f̃_{2,Δ}(f₁(x))| ≤ κ^f_2 Δ^{N^f_2}` and `‖∇f̃_{2,Δ}‖ ≤ M_{∇f̃₂}` on `[f₁(x), f̃_{1,Δ}(x)]`
for all `x ∈ B_Δ(x0)`, then `|F(x) - F̃_Δ(x)| ≤ K Δ^{N^f_F}` for all `x ∈ B_Δ(x0)`;
with `K = M_{∇f̃₂} κ^f_1 Δ̄^{N^f_1 - N^f_F} + κ^f_2 Δ̄^{N^f_2 - N^f_F}`; and `{F̃_Δ}` provides
order-`N^f_F` function accuracy of `F` at/near `x0`.

**Formalization Note.** As printed the theorem is false (counterexamples in `DISPROOF.md`): the
hypotheses on `f̃_{2,Δ}` are stated at/near `f₁(x0)`, while the proof uses them at the points
`f₁(x)` and on the segments `[f₁(x), f̃_{1,Δ}(x)]`, and the factor `M̄_{∇f₁}(x0)^{N^f_2}` in `K` cannot be
kept. This statement uses exactly what the proof uses. In case (i) the accuracy hypothesis on `f₂` is
the printed one. `Mt₂` is the bound `M_{∇f̃₂}`, a hypothesis rather than an `sSup`. -/
theorem solution {d m : ℕ} (f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (f₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (fm₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (fm₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar N₁ N₂ κ₁ κ₂ Mt₂ NF K : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 1 f₁)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ContDiff ℝ 1 (fm₂ Δ))
    (hN₁ : 0 < N₁) (hNF : NF = min N₁ N₂)
    (hK : K = Mt₂ * κ₁ * Δbar ^ (N₁ - NF) + κ₂ * Δbar ^ (N₂ - NF)) :
    (VecFunAccAt f₁ fm₁ x0 Δbar N₁ κ₁ → FunAccAt f₂ fm₂ (f₁ x0) Δbar N₂ κ₂ →
      (∀ Δ ∈ Set.Ioc 0 Δbar, ∀ y ∈ segment ℝ (f₁ x0) (fm₁ Δ x0), ‖fderiv ℝ (fm₂ Δ) y‖ ≤ Mt₂) →
      (∀ Δ ∈ Set.Ioc 0 Δbar, |f₂ (f₁ x0) - fm₂ Δ (fm₁ Δ x0)| ≤ K * Δ ^ NF) ∧
      ∃ κ, FunAccAt (fun x => f₂ (f₁ x)) (fun Δ x => fm₂ Δ (fm₁ Δ x)) x0 Δbar NF κ) ∧
    (VecFunAccNear f₁ fm₁ x0 Δbar N₁ κ₁ → 0 ≤ N₂ → 0 ≤ κ₂ →
      (∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
        |f₂ (f₁ x) - fm₂ Δ (f₁ x)| ≤ κ₂ * Δ ^ N₂) →
      (∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
        ∀ y ∈ segment ℝ (f₁ x) (fm₁ Δ x), ‖fderiv ℝ (fm₂ Δ) y‖ ≤ Mt₂) →
      (∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
        |f₂ (f₁ x) - fm₂ Δ (fm₁ Δ x)| ≤ K * Δ ^ NF) ∧
      ∃ κ, FunAccNear (fun x => f₂ (f₁ x)) (fun Δ x => fm₂ Δ (fm₁ Δ x)) x0 Δbar NF κ) := by
        have hΔbarmem : Δbar ∈ Set.Ioc 0 Δbar := ⟨hΔbar, le_rfl⟩
        have key : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ a b : EuclideanSpace ℝ (Fin m), ∀ u : ℝ,
            (∀ y ∈ segment ℝ a b, ‖fderiv ℝ (fm₂ Δ) y‖ ≤ Mt₂) → ‖a - b‖ ≤ κ₁ * Δ ^ N₁ →
            |u - fm₂ Δ a| ≤ κ₂ * Δ ^ N₂ → 0 ≤ N₂ → 0 ≤ κ₁ → 0 ≤ κ₂ →
            |u - fm₂ Δ b| ≤ K * Δ ^ NF := by
          intro Δ hΔ a b u hseg hab hu hN₂ hκ₁ hκ₂
          have hM : 0 ≤ Mt₂ := le_trans (norm_nonneg _) (hseg a (left_mem_segment ℝ a b))
          have hdiff : ∀ y ∈ segment ℝ a b, DifferentiableAt ℝ (fm₂ Δ) y := fun y _ =>
            ((hm₂ Δ hΔ).differentiable one_ne_zero) y
          have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hseg (convex_segment a b)
            (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
          rw [Real.norm_eq_abs, ← norm_neg, neg_sub] at hmvt
          have h1 : |u - fm₂ Δ b| ≤ κ₂ * Δ ^ N₂ + Mt₂ * (κ₁ * Δ ^ N₁) := by
            calc |u - fm₂ Δ b| = |(u - fm₂ Δ a) + (fm₂ Δ a - fm₂ Δ b)| := by ring_nf
              _ ≤ |u - fm₂ Δ a| + |fm₂ Δ a - fm₂ Δ b| := abs_add_le _ _
              _ ≤ κ₂ * Δ ^ N₂ + Mt₂ * (κ₁ * Δ ^ N₁) := by
                gcongr
                rw [abs_sub_comm]; exact hmvt.trans (mul_le_mul_of_nonneg_left hab hM)
          have hΔ0 := hΔ.1
          have hNF1 : 0 ≤ N₁ - NF := by rw [hNF]; linarith [min_le_left N₁ N₂]
          have hNF2 : 0 ≤ N₂ - NF := by rw [hNF]; linarith [min_le_right N₁ N₂]
          have e1 : Δ ^ N₁ = Δ ^ (N₁ - NF) * Δ ^ NF := by
            rw [← Real.rpow_add hΔ0]; ring_nf
          have e2 : Δ ^ N₂ = Δ ^ (N₂ - NF) * Δ ^ NF := by
            rw [← Real.rpow_add hΔ0]; ring_nf
          have l1 : Δ ^ (N₁ - NF) ≤ Δbar ^ (N₁ - NF) := Real.rpow_le_rpow hΔ0.le hΔ.2 hNF1
          have l2 : Δ ^ (N₂ - NF) ≤ Δbar ^ (N₂ - NF) := Real.rpow_le_rpow hΔ0.le hΔ.2 hNF2
          have hp : 0 ≤ Δ ^ NF := Real.rpow_nonneg hΔ0.le _
          rw [hK]
          calc |u - fm₂ Δ b| ≤ κ₂ * Δ ^ N₂ + Mt₂ * (κ₁ * Δ ^ N₁) := h1
            _ = κ₂ * Δ ^ (N₂ - NF) * Δ ^ NF + Mt₂ * κ₁ * Δ ^ (N₁ - NF) * Δ ^ NF := by
                rw [e1, e2]; ring
            _ ≤ κ₂ * Δbar ^ (N₂ - NF) * Δ ^ NF + Mt₂ * κ₁ * Δbar ^ (N₁ - NF) * Δ ^ NF := by
                gcongr
            _ = _ := by ring
        have hNF0 : ∀ N₂', 0 ≤ N₂' → NF = min N₁ N₂' → 0 ≤ NF := fun N₂' h e => by
          rw [e]; exact le_min hN₁.le h
        have hK0 : 0 ≤ Mt₂ → 0 ≤ κ₁ → 0 ≤ κ₂ → 0 ≤ K := fun a b c => by
          rw [hK]
          have := Real.rpow_nonneg hΔbar.le (N₁ - NF)
          have := Real.rpow_nonneg hΔbar.le (N₂ - NF)
          positivity
        refine ⟨?_, ?_⟩
        · rintro ⟨-, hκ₁, h1⟩ ⟨hN₂, hκ₂, h2⟩ hseg
          have hM : 0 ≤ Mt₂ := le_trans (norm_nonneg _)
            (hseg Δbar hΔbarmem _ (left_mem_segment ℝ _ _))
          have main : ∀ Δ ∈ Set.Ioc 0 Δbar, |f₂ (f₁ x0) - fm₂ Δ (fm₁ Δ x0)| ≤ K * Δ ^ NF :=
            fun Δ hΔ => key Δ hΔ _ _ _ (hseg Δ hΔ) (h1 Δ hΔ) (h2 Δ hΔ) hN₂ hκ₁ hκ₂
          exact ⟨main, K, hNF0 N₂ hN₂ hNF, hK0 hM hκ₁ hκ₂, main⟩
        · rintro ⟨-, hκ₁, h1⟩ hN₂ hκ₂ h2 hseg
          have hM : 0 ≤ Mt₂ := le_trans (norm_nonneg _)
            (hseg Δbar hΔbarmem x0 (Metric.mem_closedBall_self hΔbar.le) _ (left_mem_segment ℝ _ _))
          have main : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
              |f₂ (f₁ x) - fm₂ Δ (fm₁ Δ x)| ≤ K * Δ ^ NF :=
            fun Δ hΔ x hx => key Δ hΔ _ _ _ (hseg Δ hΔ x hx) (h1 Δ hΔ x hx) (h2 Δ hΔ x hx) hN₂ hκ₁ hκ₂
          exact ⟨main, K, hNF0 N₂ hN₂ hNF, hK0 hM hκ₁ hκ₂, main⟩
