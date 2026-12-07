-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:38:22.452515+00:00
-- url     : https://prove2.me/submissions/ef8d0e05-1456-479d-a9c1-f869fc97468d

import Mathlib
import Definitions.hex_82.hex_a5.Def_SurrogateOps_FunAccNear
import Definitions.hex_6c.hex_93.Def_SurrogateOps_GradAccNear

namespace SurrogateOps.Supplement

/-- **Theorem 10 (Gradient accuracy near `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of
Surrogate Models Constructed through Operations on Sub-models, arXiv:2112.08411v1, Theorem 10, p.7.
For `F = f₁f₂` and `F̃_Δ = f̃_{1,Δ}f̃_{2,Δ}`, if each class provides order-`N^f_i` function accuracy and
order-`N^g_i` gradient accuracy of `f_i` near `x0`, then `{F̃_Δ}` provides order-`N^{fg}_F` gradient
accuracy of `F` near `x0`, `N^{fg}_F = min{N^f_1, N^f_2, N^g_1, N^g_2}`.

**Formalization Note.** `∇f̃_{i,Δ}(x)` must exist on `B_Δ(x0)` for the page's statement to make
sense; `hm₁`, `hm₂` state that. The constants `κ` are arguments of the hypotheses; the conclusion's
constant is existential and depends on neither `Δ` nor `x`. -/
theorem theorem_10_p2o_stage3 {d : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (fm₁ fm₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Nf₁ Nf₂ Ng₁ Ng₂ κf₁ κf₂ κg₁ κg₂ NF : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, DifferentiableAt ℝ (fm₁ Δ) x)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, DifferentiableAt ℝ (fm₂ Δ) x)
    (hfa₁ : FunAccNear f₁ fm₁ x0 Δbar Nf₁ κf₁) (hfa₂ : FunAccNear f₂ fm₂ x0 Δbar Nf₂ κf₂)
    (hg₁ : GradAccNear f₁ fm₁ x0 Δbar Ng₁ κg₁) (hg₂ : GradAccNear f₂ fm₂ x0 Δbar Ng₂ κg₂)
    (hNF : NF = min (min Nf₁ Nf₂) (min Ng₁ Ng₂)) :
    ∃ κ, GradAccNear (fun x => f₁ x * f₂ x) (fun Δ x => fm₁ Δ x * fm₂ Δ x) x0 Δbar NF κ := by
      obtain ⟨hNf₁, hκf₁, A₁⟩ := hfa₁
      obtain ⟨hNf₂, hκf₂, A₂⟩ := hfa₂
      obtain ⟨hNg₁, hκg₁, G₁⟩ := hg₁
      obtain ⟨hNg₂, hκg₂, G₂⟩ := hg₂
      have hK : IsCompact (Metric.closedBall x0 Δbar) := isCompact_closedBall x0 Δbar
      have hx0 : x0 ∈ Metric.closedBall x0 Δbar := Metric.mem_closedBall_self hΔbar.le
      obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn
        ((hf₁.continuous.norm.add hf₂.continuous.norm).continuousOn)
      obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn
        (((hf₁.continuous_fderiv one_ne_zero).norm.add (hf₂.continuous_fderiv one_ne_zero).norm).continuousOn)
      have hb0 : ∀ x ∈ Metric.closedBall x0 Δbar, |f₁ x| ≤ B0 ∧ |f₂ x| ≤ B0 := by
        intro x hx
        have h := hB0 x hx
        rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)] at h
        simp only [Real.norm_eq_abs] at h
        exact ⟨by linarith [abs_nonneg (f₂ x)], by linarith [abs_nonneg (f₁ x)]⟩
      have hb1 : ∀ x ∈ Metric.closedBall x0 Δbar, ‖fderiv ℝ f₁ x‖ ≤ B1 ∧ ‖fderiv ℝ f₂ x‖ ≤ B1 := by
        intro x hx
        have h := hB1 x hx
        rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)] at h
        exact ⟨by linarith [norm_nonneg (fderiv ℝ f₂ x)], by linarith [norm_nonneg (fderiv ℝ f₁ x)]⟩
      have hB0n : 0 ≤ B0 := le_trans (abs_nonneg _) (hb0 x0 hx0).1
      have hB1n : 0 ≤ B1 := le_trans (norm_nonneg _) (hb1 x0 hx0).1
      have hNFn : 0 ≤ NF := by
        rw [hNF]; exact le_min (le_min hNf₁ hNf₂) (le_min hNg₁ hNg₂)
      have hpow : ∀ Δ ∈ Set.Ioc (0:ℝ) Δbar, ∀ N : ℝ, NF ≤ N → Δ ^ N ≤ Δbar ^ (N - NF) * Δ ^ NF := by
        intro Δ hΔ N hN
        have : Δ ^ N = Δ ^ NF * Δ ^ (N - NF) := by
          rw [← Real.rpow_add hΔ.1]; ring_nf
        rw [this, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hΔ.1.le _)
        exact Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith)
      have hpow0 : ∀ Δ ∈ Set.Ioc (0:ℝ) Δbar, ∀ N : ℝ, 0 ≤ N → Δ ^ N ≤ Δbar ^ N := by
        intro Δ hΔ N hN
        exact Real.rpow_le_rpow hΔ.1.le hΔ.2 hN
      have h1 : NF ≤ Nf₁ := by rw [hNF]; exact le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : NF ≤ Nf₂ := by rw [hNF]; exact le_trans (min_le_left _ _) (min_le_right _ _)
      have h3 : NF ≤ Ng₁ := by rw [hNF]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      have h4 : NF ≤ Ng₂ := by rw [hNF]; exact le_trans (min_le_right _ _) (min_le_right _ _)
      refine ⟨κf₁ * Δbar ^ (Nf₁ - NF) * B1 + (B0 + κf₁ * Δbar ^ Nf₁) * (κg₂ * Δbar ^ (Ng₂ - NF))
        + κf₂ * Δbar ^ (Nf₂ - NF) * B1 + (B0 + κf₂ * Δbar ^ Nf₂) * (κg₁ * Δbar ^ (Ng₁ - NF)),
        hNFn, by positivity, ?_⟩
      intro Δ hΔ x hx
      have hxb : x ∈ Metric.closedBall x0 Δbar := Metric.closedBall_subset_closedBall hΔ.2 hx
      have hd1 := hm₁ Δ hΔ x hx
      have hd2 := hm₂ Δ hΔ x hx
      have he1 : fderiv ℝ (fun x => f₁ x * f₂ x) x = f₁ x • fderiv ℝ f₂ x + f₂ x • fderiv ℝ f₁ x :=
        fderiv_fun_mul (hf₁.differentiable one_ne_zero x) (hf₂.differentiable one_ne_zero x)
      have he2 : fderiv ℝ (fun x => fm₁ Δ x * fm₂ Δ x) x
          = fm₁ Δ x • fderiv ℝ (fm₂ Δ) x + fm₂ Δ x • fderiv ℝ (fm₁ Δ) x :=
        fderiv_fun_mul hd1 hd2
      simp only
      rw [he1, he2]
      set a1 := f₁ x; set a2 := f₂ x; set b1 := fm₁ Δ x; set b2 := fm₂ Δ x
      set g1 := fderiv ℝ f₁ x; set g2 := fderiv ℝ f₂ x
      set h1' := fderiv ℝ (fm₁ Δ) x; set h2' := fderiv ℝ (fm₂ Δ) x
      have key : a1 • g2 + a2 • g1 - (b1 • h2' + b2 • h1')
          = (a1 - b1) • g2 + b1 • (g2 - h2') + (a2 - b2) • g1 + b2 • (g1 - h1') := by
        simp only [sub_smul, smul_sub]; abel
      rw [key]
      have eA1 := A₁ Δ hΔ x hx
      have eA2 := A₂ Δ hΔ x hx
      have eG1 := G₁ Δ hΔ x hx
      have eG2 := G₂ Δ hΔ x hx
      obtain ⟨ba1, ba2⟩ := hb0 x hxb
      obtain ⟨bg1, bg2⟩ := hb1 x hxb
      have p1 := hpow Δ hΔ Nf₁ h1
      have p2 := hpow Δ hΔ Nf₂ h2
      have p3 := hpow Δ hΔ Ng₁ h3
      have p4 := hpow Δ hΔ Ng₂ h4
      have q1 := hpow0 Δ hΔ Nf₁ hNf₁
      have q2 := hpow0 Δ hΔ Nf₂ hNf₂
      have hP : 0 ≤ Δ ^ NF := Real.rpow_nonneg hΔ.1.le _
      have hb1abs : |b1| ≤ B0 + κf₁ * Δbar ^ Nf₁ := by
        have : |b1| ≤ |a1| + |a1 - b1| := by
          calc |b1| = |a1 - (a1 - b1)| := by ring_nf
            _ ≤ |a1| + |a1 - b1| := abs_sub _ _
        nlinarith
      have hb2abs : |b2| ≤ B0 + κf₂ * Δbar ^ Nf₂ := by
        have : |b2| ≤ |a2| + |a2 - b2| := by
          calc |b2| = |a2 - (a2 - b2)| := by ring_nf
            _ ≤ |a2| + |a2 - b2| := abs_sub _ _
        nlinarith
      have t1 : ‖(a1 - b1) • g2‖ ≤ κf₁ * Δbar ^ (Nf₁ - NF) * B1 * Δ ^ NF := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |a1 - b1| * ‖g2‖ ≤ (κf₁ * (Δbar ^ (Nf₁ - NF) * Δ ^ NF)) * B1 :=
              mul_le_mul (le_trans eA1 (mul_le_mul_of_nonneg_left p1 hκf₁)) bg2 (norm_nonneg _)
                (by positivity)
          _ = _ := by ring
      have t2 : ‖b1 • (g2 - h2')‖ ≤ (B0 + κf₁ * Δbar ^ Nf₁) * (κg₂ * Δbar ^ (Ng₂ - NF)) * Δ ^ NF := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |b1| * ‖g2 - h2'‖ ≤ (B0 + κf₁ * Δbar ^ Nf₁) * (κg₂ * (Δbar ^ (Ng₂ - NF) * Δ ^ NF)) :=
              mul_le_mul hb1abs (le_trans eG2 (mul_le_mul_of_nonneg_left p4 hκg₂)) (norm_nonneg _)
                (by positivity)
          _ = _ := by ring
      have t3 : ‖(a2 - b2) • g1‖ ≤ κf₂ * Δbar ^ (Nf₂ - NF) * B1 * Δ ^ NF := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |a2 - b2| * ‖g1‖ ≤ (κf₂ * (Δbar ^ (Nf₂ - NF) * Δ ^ NF)) * B1 :=
              mul_le_mul (le_trans eA2 (mul_le_mul_of_nonneg_left p2 hκf₂)) bg1 (norm_nonneg _)
                (by positivity)
          _ = _ := by ring
      have t4 : ‖b2 • (g1 - h1')‖ ≤ (B0 + κf₂ * Δbar ^ Nf₂) * (κg₁ * Δbar ^ (Ng₁ - NF)) * Δ ^ NF := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |b2| * ‖g1 - h1'‖ ≤ (B0 + κf₂ * Δbar ^ Nf₂) * (κg₁ * (Δbar ^ (Ng₁ - NF) * Δ ^ NF)) :=
              mul_le_mul hb2abs (le_trans eG1 (mul_le_mul_of_nonneg_left p3 hκg₁)) (norm_nonneg _)
                (by positivity)
          _ = _ := by ring
      calc _ ≤ ‖(a1 - b1) • g2‖ + ‖b1 • (g2 - h2')‖ + ‖(a2 - b2) • g1‖ + ‖b2 • (g1 - h1')‖ :=
            norm_add₄_le
        _ ≤ _ := by linarith

end SurrogateOps.Supplement

theorem solution : type_of% @SurrogateOps.Supplement.theorem_10_p2o_stage3 := @SurrogateOps.Supplement.theorem_10_p2o_stage3
