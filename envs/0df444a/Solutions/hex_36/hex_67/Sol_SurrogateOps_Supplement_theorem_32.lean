-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_32
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:43:52.135499+00:00
-- url     : https://prove2.me/submissions/45c17357-0644-44b2-869f-61e8c1505347

import Mathlib
import Definitions.hex_6c.hex_93.Def_SurrogateOps_GradAccNear
import Definitions.hex_ad.hex_85.Def_SurrogateOps_Supplement_VecFunAccNear
import Definitions.hex_cc.hex_9b.Def_SurrogateOps_Supplement_VecGradAccNear

open SurrogateOps
open SurrogateOps.Supplement

/-- **Theorem 32 (Gradient accuracy near `x0`), corrected.** Chen, Hare, Jarry-Bolduc, Error
Analysis of Surrogate Models Constructed through Operations on Sub-models, arXiv:2112.08411v1,
Theorem 32, p.20, and its proof, p.21 (standing assumptions of §5, p.18).
For `f₁ : ℝ^d → ℝ^m`, `f₂ : ℝ^m → ℝ` in `C¹`, `F = f₂ ∘ f₁`, `F̃_Δ = f̃_{2,Δ} ∘ f̃_{1,Δ}`: if
`{f̃_{1,Δ}}` provides order-`N^f_1` function and order-`N^g_1` gradient accuracy of `f₁` near `x0`,
`f̃_{2,Δ}` has order-`N^f_2` function and order-`N^g_2` gradient accuracy of `f₂` at the points
`f₁(x)`, `x ∈ B_Δ(x0)`, `N^f_1 > 0`, `{f̃_{2,Δ}} ⊆ C²`, and `‖∇²f̃_{2,Δ}‖ ≤ M_{∇²f̃₂}` on the segments
`[f₁(x), f̃_{1,Δ}(x)]`, `x ∈ B_Δ(x0)`, then `{F̃_Δ}` provides order-`N^{fg}_F` gradient accuracy of `F`
near `x0`, `N^{fg}_F = min{N^f_1, N^f_2, N^g_1, N^g_2}`.

**Formalization Note.** As printed the theorem is false (counterexamples in `DISPROOF.md`): the page
assumes accuracy and the Hessian bound of `f̃_{2,Δ}` near `f₁(x0)` (on `B_Δ(f₁(x0))`), while the two
displays of the proof use them at `f₁(x)` and on `[f₁(x), f̃_{1,Δ}(x)]`, which leave that ball. This
statement assumes exactly what the proof uses. `∇f₁` is the Jacobian with its operator norm, `∇²f̃₂` is
`fderiv ℝ (fderiv ℝ ·)` with its operator norm. `hm₁` states that `∇f̃_{1,Δ}` exists on `B_Δ(x0)`. -/
theorem solution {d m : ℕ} (f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (f₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (fm₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (fm₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Nf₁ Nf₂ Ng₁ Ng₂ κf₁ κf₂ κg₁ κg₂ Mht₂ NF : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, DifferentiableAt ℝ (fm₁ Δ) x)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ContDiff ℝ 2 (fm₂ Δ))
    (hfa₁ : VecFunAccNear f₁ fm₁ x0 Δbar Nf₁ κf₁)
    (hg₁ : VecGradAccNear f₁ fm₁ x0 Δbar Ng₁ κg₁)
    (hNf₂ : 0 ≤ Nf₂) (hκf₂ : 0 ≤ κf₂) (hNg₂ : 0 ≤ Ng₂) (hκg₂ : 0 ≤ κg₂)
    (hfa₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
      |f₂ (f₁ x) - fm₂ Δ (f₁ x)| ≤ κf₂ * Δ ^ Nf₂)
    (hg₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
      ‖fderiv ℝ f₂ (f₁ x) - fderiv ℝ (fm₂ Δ) (f₁ x)‖ ≤ κg₂ * Δ ^ Ng₂)
    (hN₁ : 0 < Nf₁)
    (hMht₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
      ∀ y ∈ segment ℝ (f₁ x) (fm₁ Δ x), ‖fderiv ℝ (fderiv ℝ (fm₂ Δ)) y‖ ≤ Mht₂)
    (hNF : NF = min (min Nf₁ Nf₂) (min Ng₁ Ng₂)) :
    ∃ κ, GradAccNear (fun x => f₂ (f₁ x)) (fun Δ x => fm₂ Δ (fm₁ Δ x)) x0 Δbar NF κ := by
      obtain ⟨hNf₁0, hκf₁, hfa₁⟩ := hfa₁
      obtain ⟨hNg₁0, hκg₁, hg₁⟩ := hg₁
      have hNF0 : 0 ≤ NF := by
        rw [hNF]; exact le_min (le_min hNf₁0 hNf₂) (le_min hNg₁0 hNg₂)
      have hNFf₁ : NF ≤ Nf₁ := by rw [hNF]; exact le_trans (min_le_left _ _) (min_le_left _ _)
      have hNFg₁ : NF ≤ Ng₁ := by rw [hNF]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      have hNFg₂ : NF ≤ Ng₂ := by rw [hNF]; exact le_trans (min_le_right _ _) (min_le_right _ _)
      obtain ⟨A0, hA0⟩ := (isCompact_closedBall x0 Δbar).exists_bound_of_continuousOn
        (f := fun x => fderiv ℝ f₂ (f₁ x))
        ((hf₂.continuous_fderiv one_ne_zero).comp hf₁.continuous).continuousOn
      obtain ⟨B0, hB0⟩ := (isCompact_closedBall x0 Δbar).exists_bound_of_continuousOn
        (f := fun x => fderiv ℝ f₁ x) (hf₁.continuous_fderiv one_ne_zero).continuousOn
      set A := max A0 0
      set B := max B0 0
      set M := max Mht₂ 0
      have hA : 0 ≤ A := le_max_right _ _
      have hB : 0 ≤ B := le_max_right _ _
      have hM : 0 ≤ M := le_max_right _ _
      set D := B + κg₁ * Δbar ^ Ng₁
      have hD : 0 ≤ D := add_nonneg hB (mul_nonneg hκg₁ (Real.rpow_nonneg hΔbar.le _))
      -- power comparison
      have hpow : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ N : ℝ, NF ≤ N → Δ ^ N ≤ Δbar ^ (N - NF) * Δ ^ NF := by
        intro Δ hΔ N hN
        have h1 : Δ ^ N = Δ ^ (N - NF) * Δ ^ NF := by
          rw [← Real.rpow_add hΔ.1]; congr 1; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith)) (Real.rpow_nonneg hΔ.1.le _)
      refine ⟨A * κg₁ * Δbar ^ (Ng₁ - NF) + κg₂ * Δbar ^ (Ng₂ - NF) * D
          + M * κf₁ * Δbar ^ (Nf₁ - NF) * D, hNF0, ?_, ?_⟩
      · have := Real.rpow_nonneg hΔbar.le
        positivity
      intro Δ hΔ x hx
      have hxbar : x ∈ Metric.closedBall x0 Δbar := Metric.closedBall_subset_closedBall hΔ.2 hx
      have hd1 : DifferentiableAt ℝ (fm₁ Δ) x := hm₁ Δ hΔ x hx
      have hC2 := hm₂ Δ hΔ
      have hd2 : Differentiable ℝ (fm₂ Δ) := hC2.differentiable (by norm_num)
      have hdd2 : Differentiable ℝ (fderiv ℝ (fm₂ Δ)) :=
        (hC2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
      have e1 : fderiv ℝ (fun x => f₂ (f₁ x)) x = (fderiv ℝ f₂ (f₁ x)).comp (fderiv ℝ f₁ x) :=
        fderiv_comp x ((hf₂.differentiable one_ne_zero) _) ((hf₁.differentiable one_ne_zero) _)
      have e2 : fderiv ℝ (fun x => fm₂ Δ (fm₁ Δ x)) x
          = (fderiv ℝ (fm₂ Δ) (fm₁ Δ x)).comp (fderiv ℝ (fm₁ Δ) x) :=
        fderiv_comp x (hd2 _) hd1
      rw [e1, e2]
      set P := fderiv ℝ f₂ (f₁ x)
      set Q := fderiv ℝ (fm₂ Δ) (f₁ x)
      set R := fderiv ℝ (fm₂ Δ) (fm₁ Δ x)
      set J := fderiv ℝ f₁ x
      set K := fderiv ℝ (fm₁ Δ) x
      have split : P.comp J - R.comp K = P.comp (J - K) + (P - Q).comp K + (Q - R).comp K := by
        ext v; simp
      have hP : ‖P‖ ≤ A := le_trans (hA0 x hxbar) (le_max_left _ _)
      have hJK : ‖J - K‖ ≤ κg₁ * Δ ^ Ng₁ := hg₁ Δ hΔ x hx
      have hK : ‖K‖ ≤ D := by
        have : ‖K‖ ≤ ‖J‖ + ‖J - K‖ := by
          have := norm_sub_le J (J - K); simpa using this
        have hJ : ‖J‖ ≤ B := le_trans (hB0 x hxbar) (le_max_left _ _)
        have : κg₁ * Δ ^ Ng₁ ≤ κg₁ * Δbar ^ Ng₁ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΔ.1.le hΔ.2 hNg₁0) hκg₁
        linarith
      have hPQ : ‖P - Q‖ ≤ κg₂ * Δ ^ Ng₂ := hg₂ Δ hΔ x hx
      have hQR : ‖Q - R‖ ≤ M * (κf₁ * Δ ^ Nf₁) := by
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (fm₂ Δ))
          (s := segment ℝ (f₁ x) (fm₁ Δ x)) (x := fm₁ Δ x) (y := f₁ x) (C := M)
          (fun y _ => hdd2 y) (fun y hy => le_trans (hMht₂ Δ hΔ x hx y hy) (le_max_left _ _))
          (convex_segment _ _) (right_mem_segment _ _ _) (left_mem_segment _ _ _)
        calc ‖Q - R‖ ≤ M * ‖f₁ x - fm₁ Δ x‖ := hmv
          _ ≤ M * (κf₁ * Δ ^ Nf₁) := mul_le_mul_of_nonneg_left (hfa₁ Δ hΔ x hx) hM
      have hp1 := hpow Δ hΔ Ng₁ hNFg₁
      have hp2 := hpow Δ hΔ Ng₂ hNFg₂
      have hp3 := hpow Δ hΔ Nf₁ hNFf₁
      have hΔp : 0 ≤ Δ ^ Ng₁ := Real.rpow_nonneg hΔ.1.le _
      have hΔp2 : 0 ≤ Δ ^ Ng₂ := Real.rpow_nonneg hΔ.1.le _
      have hΔp3 : 0 ≤ Δ ^ Nf₁ := Real.rpow_nonneg hΔ.1.le _
      rw [split]
      calc ‖P.comp (J - K) + (P - Q).comp K + (Q - R).comp K‖
          ≤ ‖P‖ * ‖J - K‖ + ‖P - Q‖ * ‖K‖ + ‖Q - R‖ * ‖K‖ := by
            refine le_trans (norm_add₃_le) ?_
            gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ A * (κg₁ * Δ ^ Ng₁) + κg₂ * Δ ^ Ng₂ * D + M * (κf₁ * Δ ^ Nf₁) * D := by
            gcongr
        _ ≤ A * (κg₁ * (Δbar ^ (Ng₁ - NF) * Δ ^ NF)) + κg₂ * (Δbar ^ (Ng₂ - NF) * Δ ^ NF) * D
              + M * (κf₁ * (Δbar ^ (Nf₁ - NF) * Δ ^ NF)) * D := by
            gcongr
        _ = _ := by ring
