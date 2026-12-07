-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_18
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:39:28.757294+00:00
-- url     : https://prove2.me/submissions/d3d528fb-2d34-46a9-bb9e-cc170dd80ae0

import Mathlib
import Definitions.hex_82.hex_a5.Def_SurrogateOps_FunAccNear
import Definitions.hex_6c.hex_93.Def_SurrogateOps_GradAccNear

namespace SurrogateOps.Supplement

/-- **Theorem 18 (Gradient accuracy near `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of
Surrogate Models Constructed through Operations on Sub-models, arXiv:2112.08411v1, Theorem 18, p.11.
For `F = f₁⋯f_n` and `F̃_Δ = f̃_{1,Δ}⋯f̃_{n,Δ}`, if each class provides order-`N^f_i` function accuracy
and order-`N^g_i` gradient accuracy of `f_i` near `x0`, then `{F̃_Δ}` provides order-`N^{fg}_F` gradient
accuracy of `F` near `x0`, `N^{fg}_F = min{N^f_i, N^g_i : i = 1, …, n}`.

**Formalization Note.** `Fin n` replaces `{1, …, n}`; `IsLeast (Set.range Nf ∪ Set.range Ng) NF` says
`NF` is the minimum of all `N^f_i`, `N^g_i` and forces `n ≥ 1`, the page's implicit range of `n`.
`∇f̃_{i,Δ}(x)` must exist on `B_Δ(x0)`; `hm` states that. -/
theorem theorem_18_p2o_stage3 {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fm : Fin n → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar NF : ℝ) (Nf Ng κf κg : Fin n → ℝ)
    (hΔbar : 0 < Δbar) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hm : ∀ i, ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, DifferentiableAt ℝ (fm i Δ) x)
    (hfa : ∀ i, FunAccNear (f i) (fm i) x0 Δbar (Nf i) (κf i))
    (hg : ∀ i, GradAccNear (f i) (fm i) x0 Δbar (Ng i) (κg i))
    (hNF : IsLeast (Set.range Nf ∪ Set.range Ng) NF) :
    ∃ κ, GradAccNear (fun x => ∏ i, f i x) (fun Δ x => ∏ i, fm i Δ x) x0 Δbar NF κ := by
      have hC : ∀ i, ∃ C, 0 ≤ C ∧ ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
          |f i x| ≤ C ∧ |fm i Δ x| ≤ C ∧ ‖fderiv ℝ (f i) x‖ ≤ C ∧ ‖fderiv ℝ (fm i Δ) x‖ ≤ C ∧
          |f i x - fm i Δ x| ≤ C * Δ ^ NF ∧
          ‖fderiv ℝ (f i) x - fderiv ℝ (fm i Δ) x‖ ≤ C * Δ ^ NF := by
        intro i
        obtain ⟨hNf0, hκf0, hfa'⟩ := hfa i
        obtain ⟨hNg0, hκg0, hg'⟩ := hg i
        have hcont := (hf i).continuous
        have hcont' := (hf i).continuous_fderiv one_ne_zero
        obtain ⟨A, hA⟩ := (isCompact_closedBall x0 Δbar).exists_bound_of_continuousOn hcont.continuousOn
        obtain ⟨B, hB⟩ := (isCompact_closedBall x0 Δbar).exists_bound_of_continuousOn hcont'.continuousOn
        have hNFf : NF ≤ Nf i := hNF.2 (Or.inl ⟨i, rfl⟩)
        have hNFg : NF ≤ Ng i := hNF.2 (Or.inr ⟨i, rfl⟩)
        have n1 : 0 ≤ κf i * Δbar ^ (Nf i) := mul_nonneg hκf0 (Real.rpow_nonneg hΔbar.le _)
        have n2 : 0 ≤ κg i * Δbar ^ (Ng i) := mul_nonneg hκg0 (Real.rpow_nonneg hΔbar.le _)
        have n3 : 0 ≤ κf i * Δbar ^ (Nf i - NF) := mul_nonneg hκf0 (Real.rpow_nonneg hΔbar.le _)
        have n4 : 0 ≤ κg i * Δbar ^ (Ng i - NF) := mul_nonneg hκg0 (Real.rpow_nonneg hΔbar.le _)
        have nA := abs_nonneg A
        have nB := abs_nonneg B
        have lA := le_abs_self A
        have lB := le_abs_self B
        refine ⟨|A| + |B| + κf i * Δbar ^ (Nf i) + κg i * Δbar ^ (Ng i) + κf i * Δbar ^ (Nf i - NF)
          + κg i * Δbar ^ (Ng i - NF), by linarith, ?_⟩
        intro Δ hΔ x hx
        have hxb : x ∈ Metric.closedBall x0 Δbar := Metric.closedBall_subset_closedBall hΔ.2 hx
        have h1 := hA x hxb
        have h2 := hB x hxb
        rw [Real.norm_eq_abs] at h1
        have h3 := hfa' Δ hΔ x hx
        have h4 := hg' Δ hΔ x hx
        have p1 : κf i * Δ ^ (Nf i) ≤ κf i * Δbar ^ (Nf i) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΔ.1.le hΔ.2 hNf0) hκf0
        have p2 : κg i * Δ ^ (Ng i) ≤ κg i * Δbar ^ (Ng i) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΔ.1.le hΔ.2 hNg0) hκg0
        have hDN := Real.rpow_nonneg hΔ.1.le NF
        have q1 : κf i * Δ ^ (Nf i) ≤ κf i * Δbar ^ (Nf i - NF) * Δ ^ NF := by
          have : Δ ^ (Nf i) = Δ ^ (Nf i - NF) * Δ ^ NF := by rw [← Real.rpow_add hΔ.1]; ring_nf
          rw [this, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith)) hDN) hκf0
        have q2 : κg i * Δ ^ (Ng i) ≤ κg i * Δbar ^ (Ng i - NF) * Δ ^ NF := by
          have : Δ ^ (Ng i) = Δ ^ (Ng i - NF) * Δ ^ NF := by rw [← Real.rpow_add hΔ.1]; ring_nf
          rw [this, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith)) hDN) hκg0
        have r1 : |fm i Δ x| - |f i x| ≤ |f i x - fm i Δ x| := by
          rw [abs_sub_comm (f i x)]; exact abs_sub_abs_le_abs_sub _ _
        have r2 : ‖fderiv ℝ (fm i Δ) x‖ - ‖fderiv ℝ (f i) x‖ ≤
            ‖fderiv ℝ (f i) x - fderiv ℝ (fm i Δ) x‖ := by
          rw [norm_sub_rev (fderiv ℝ (f i) x)]; exact norm_sub_norm_le _ _
        have s1 : κf i * Δbar ^ (Nf i - NF) * Δ ^ NF ≤ (|A| + |B| + κf i * Δbar ^ (Nf i) +
            κg i * Δbar ^ (Ng i) + κf i * Δbar ^ (Nf i - NF) + κg i * Δbar ^ (Ng i - NF)) * Δ ^ NF :=
          mul_le_mul_of_nonneg_right (by linarith) hDN
        have s2 : κg i * Δbar ^ (Ng i - NF) * Δ ^ NF ≤ (|A| + |B| + κf i * Δbar ^ (Nf i) +
            κg i * Δbar ^ (Ng i) + κf i * Δbar ^ (Nf i - NF) + κg i * Δbar ^ (Ng i - NF)) * Δ ^ NF :=
          mul_le_mul_of_nonneg_right (by linarith) hDN
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      choose C hC0 hC using hC
      have key : ∀ s : Finset (Fin n), ∃ K, 0 ≤ K ∧ ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
          DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x ∧
          DifferentiableAt ℝ (fun y => ∏ i ∈ s, fm i Δ y) x ∧
          |∏ i ∈ s, f i x| ≤ K ∧ |∏ i ∈ s, fm i Δ x| ≤ K ∧
          ‖fderiv ℝ (fun y => ∏ i ∈ s, f i y) x‖ ≤ K ∧
          ‖fderiv ℝ (fun y => ∏ i ∈ s, fm i Δ y) x‖ ≤ K ∧
          |∏ i ∈ s, f i x - ∏ i ∈ s, fm i Δ x| ≤ K * Δ ^ NF ∧
          ‖fderiv ℝ (fun y => ∏ i ∈ s, f i y) x - fderiv ℝ (fun y => ∏ i ∈ s, fm i Δ y) x‖
            ≤ K * Δ ^ NF := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          refine ⟨1, zero_le_one, fun Δ hΔ x hx => ?_⟩
          have := Real.rpow_nonneg hΔ.1.le NF
          simp [this]
        | insert a s ha ih =>
          obtain ⟨K, hK0, hK⟩ := ih
          refine ⟨4 * C a * K, by have := hC0 a; positivity, fun Δ hΔ x hx => ?_⟩
          obtain ⟨d1, d2, b1, b2, b3, b4, b5, b6⟩ := hK Δ hΔ x hx
          obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC a Δ hΔ x hx
          have hCa := hC0 a
          have hDN := Real.rpow_nonneg hΔ.1.le NF
          have e1 : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y :=
            funext fun y => Finset.prod_insert ha
          have e2 : (fun y => ∏ i ∈ insert a s, fm i Δ y) = fun y => fm a Δ y * ∏ i ∈ s, fm i Δ y :=
            funext fun y => Finset.prod_insert ha
          have da : DifferentiableAt ℝ (f a) x := ((hf a).differentiable one_ne_zero) x
          have dma : DifferentiableAt ℝ (fm a Δ) x := hm a Δ hΔ x hx
          rw [e1, e2, Finset.prod_insert ha, Finset.prod_insert ha, fderiv_fun_mul da d1, fderiv_fun_mul dma d2]
          set P := ∏ i ∈ s, f i x
          set Q := ∏ i ∈ s, fm i Δ x
          set dP := fderiv ℝ (fun y => ∏ i ∈ s, f i y) x
          set dQ := fderiv ℝ (fun y => ∏ i ∈ s, fm i Δ y) x
          have hCK : 0 ≤ C a * K := mul_nonneg hCa hK0
          have hCKD : 0 ≤ C a * K * Δ ^ NF := mul_nonneg hCK hDN
          refine ⟨da.fun_mul d1, dma.fun_mul d2, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [abs_mul]
            have := mul_le_mul c1 b1 (abs_nonneg _) hCa
            linarith
          · rw [abs_mul]
            have := mul_le_mul c2 b2 (abs_nonneg _) hCa
            linarith
          · refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            have := mul_le_mul c1 b3 (norm_nonneg _) hCa
            have := mul_le_mul b1 c3 (norm_nonneg _) hK0
            linarith
          · refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            have := mul_le_mul c2 b4 (norm_nonneg _) hCa
            have := mul_le_mul b2 c4 (norm_nonneg _) hK0
            linarith
          · have : f a x * P - fm a Δ x * Q = f a x * (P - Q) + (f a x - fm a Δ x) * Q := by ring
            rw [this]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have := mul_le_mul c1 b5 (abs_nonneg _) hCa
            have := mul_le_mul c5 b2 (abs_nonneg _) (mul_nonneg hCa hDN)
            nlinarith
          · have : f a x • dP + P • fderiv ℝ (f a) x - (fm a Δ x • dQ + Q • fderiv ℝ (fm a Δ) x) =
                f a x • (dP - dQ) + (f a x - fm a Δ x) • dQ + P • (fderiv ℝ (f a) x - fderiv ℝ (fm a Δ) x)
                + (P - Q) • fderiv ℝ (fm a Δ) x := by
              simp only [smul_sub, sub_smul]; abel
            rw [this]
            have m1 := norm_add_le (f a x • (dP - dQ) + (f a x - fm a Δ x) • dQ +
              P • (fderiv ℝ (f a) x - fderiv ℝ (fm a Δ) x)) ((P - Q) • fderiv ℝ (fm a Δ) x)
            have m2 := norm_add_le (f a x • (dP - dQ) + (f a x - fm a Δ x) • dQ)
              (P • (fderiv ℝ (f a) x - fderiv ℝ (fm a Δ) x))
            have m3 := norm_add_le (f a x • (dP - dQ)) ((f a x - fm a Δ x) • dQ)
            rw [norm_smul, Real.norm_eq_abs] at m1 m2 m3
            rw [norm_smul, Real.norm_eq_abs] at m3
            have := mul_le_mul c1 b6 (norm_nonneg _) hCa
            have := mul_le_mul c5 b4 (norm_nonneg _) (mul_nonneg hCa hDN)
            have := mul_le_mul b1 c6 (norm_nonneg _) hK0
            have := mul_le_mul b5 c4 (norm_nonneg _) (mul_nonneg hK0 hDN)
            nlinarith
      obtain ⟨K, hK0, hK⟩ := key Finset.univ
      have hNF0 : 0 ≤ NF := by
        rcases hNF.1 with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact (hfa i).1
        · exact (hg i).1
      exact ⟨K, hNF0, hK0, fun Δ hΔ x hx => (hK Δ hΔ x hx).2.2.2.2.2.2.2⟩

end SurrogateOps.Supplement

theorem solution : type_of% @SurrogateOps.Supplement.theorem_18_p2o_stage3 := @SurrogateOps.Supplement.theorem_18_p2o_stage3
