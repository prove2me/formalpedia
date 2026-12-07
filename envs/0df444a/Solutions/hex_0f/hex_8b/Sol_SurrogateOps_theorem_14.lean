-- Prove2me | solution 1 for SurrogateOps.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:08:18.677187+00:00
-- url     : https://prove2.me/submissions/37cc2ecf-568b-49fa-a768-c3d6359793c4

import Mathlib
import Definitions.hex_46.hex_5a.Def_SurrogateOps_FunAccAt
import Definitions.hex_82.hex_a5.Def_SurrogateOps_FunAccNear

open SurrogateOps

/-- **Theorem 14 (Function accuracy at/near `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of Surrogate Models Constructed through Operations on
Sub-models, arXiv:2112.08411v1, Theorem 14, eq. (1), p.9.
For `F = f₁⋯f_n`, `F̃_Δ = f̃_{1,Δ}⋯f̃_{n,Δ}` and `N_F = min{N_i}`: in case (i) (accuracy at `x0`)
`|F(x0) - F̃_Δ(x0)| ≤ K Δ^{N_F}`, in case (ii) (accuracy near `x0`) the same bound for every
`x ∈ B_Δ(x0)`, with `K` the minimum (1) over all permutations `σ ∈ S_n`; and `{F̃_Δ}` provides
order-`N_F` accuracy at/near `x0`.

**Formalization Note.** `Fin n` replaces `{1, …, n}`, and `Finset.Iio i`, `Finset.Ioi i` are the
positions before and after `i`. `IsLeast (Set.range _) _` says "is the minimum of"; it forces
`n ≥ 1`, the page's implicit range of `n`. `Mf i` bounds `|f i|` on `B_Δ̄(x0)` (p.4). `Mft i` is the
uniform bound of the `i`-th class (Corollary 5): at `x0` in case (i), near `x0` in case (ii). -/
theorem solution {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fm : Fin n → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar NF K : ℝ) (N κ Mf Mft : Fin n → ℝ)
    (hΔbar : 0 < Δbar) (hf : ∀ i, Continuous (f i))
    (hMf : ∀ i, ∀ x ∈ Metric.closedBall x0 Δbar, |f i x| ≤ Mf i)
    (hNF : IsLeast (Set.range N) NF)
    (hK : IsLeast (Set.range fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin n, ((∏ j ∈ Finset.Iio i, Mf (σ j)) * (∏ k ∈ Finset.Ioi i, Mft (σ k)))
        * κ (σ i) * Δbar ^ (N (σ i) - NF)) K) :
    ((∀ i, FunAccAt (f i) (fm i) x0 Δbar (N i) (κ i)) →
      (∀ i, ∀ Δ ∈ Set.Ioc 0 Δbar, |fm i Δ x0| ≤ Mft i) →
      (∀ Δ ∈ Set.Ioc 0 Δbar,
        |(∏ i, f i x0) - ∏ i, fm i Δ x0| ≤ K * Δ ^ NF) ∧
      ∃ κ', FunAccAt (fun x => ∏ i, f i x) (fun Δ x => ∏ i, fm i Δ x) x0 Δbar NF κ') ∧
    ((∀ i, FunAccNear (f i) (fm i) x0 Δbar (N i) (κ i)) →
      (∀ i, ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, |fm i Δ x| ≤ Mft i) →
      (∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
        |(∏ i, f i x) - ∏ i, fm i Δ x| ≤ K * Δ ^ NF) ∧
      ∃ κ', FunAccNear (fun x => ∏ i, f i x) (fun Δ x => ∏ i, fm i Δ x) x0 Δbar NF κ') := by
        have key : ∀ (a b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (A B c : Fin n → ℝ),
            (∀ i, |a i| ≤ A i) → (∀ i, |b i| ≤ B i) → (∀ i, |a i - b i| ≤ c i) →
            |(∏ i, a i) - ∏ i, b i| ≤ ∑ i : Fin n, ((∏ j ∈ Finset.Iio i, A (σ j)) *
              (∏ k ∈ Finset.Ioi i, B (σ k))) * c (σ i) := by
          intro a b σ A B c hA hB hc
          rw [← Equiv.prod_comp σ a, ← Equiv.prod_comp σ b]
          have h := Finset.prod_add_ordered Finset.univ (fun i => b (σ i))
            (fun i => a (σ i) - b (σ i))
          simp only [add_sub_cancel] at h
          rw [h, add_sub_cancel_left]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have e1 : (Finset.univ.filter fun j => j < i) = Finset.Iio i := by
            ext j; simp
          have e2 : (Finset.univ.filter fun j => i < j) = Finset.Ioi i := by
            ext j; simp
          rw [e1, e2, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
          have p1 : ∏ j ∈ Finset.Iio i, |a (σ j)| ≤ ∏ j ∈ Finset.Iio i, A (σ j) :=
            Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hA _)
          have p2 : ∏ j ∈ Finset.Ioi i, |b (σ j)| ≤ ∏ j ∈ Finset.Ioi i, B (σ j) :=
            Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hB _)
          have q1 : 0 ≤ ∏ j ∈ Finset.Iio i, |a (σ j)| := Finset.prod_nonneg fun _ _ => abs_nonneg _
          have q2 : 0 ≤ ∏ j ∈ Finset.Ioi i, |b (σ j)| := Finset.prod_nonneg fun _ _ => abs_nonneg _
          have q3 : 0 ≤ ∏ j ∈ Finset.Iio i, A (σ j) := q1.trans p1
          calc |a (σ i) - b (σ i)| * (∏ j ∈ Finset.Iio i, |a (σ j)|) * ∏ j ∈ Finset.Ioi i, |b (σ j)|
              = ((∏ j ∈ Finset.Iio i, |a (σ j)|) * ∏ j ∈ Finset.Ioi i, |b (σ j)|)
                  * |a (σ i) - b (σ i)| := by ring
            _ ≤ ((∏ j ∈ Finset.Iio i, A (σ j)) * ∏ j ∈ Finset.Ioi i, B (σ j)) * c (σ i) := by
                apply mul_le_mul (mul_le_mul p1 p2 q2 q3) (hc _) (abs_nonneg _)
                exact mul_nonneg q3 (q2.trans p2)
        obtain ⟨σ, hσ⟩ := hK.1
        have hdel : ∀ i Δ, Δ ∈ Set.Ioc (0:ℝ) Δbar → 0 ≤ κ i →
            κ i * Δ ^ N i ≤ κ i * Δbar ^ (N i - NF) * Δ ^ NF := by
          intro i Δ hΔ hκ
          have hNi : NF ≤ N i := hNF.2 ⟨i, rfl⟩
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hκ
          have : Δ ^ N i = Δ ^ (N i - NF) * Δ ^ NF := by
            rw [← Real.rpow_add hΔ.1]; congr 1; ring
          rw [this]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hΔ.1.le _)
          exact Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith)
        have hfin : ∀ Δ : ℝ, ∑ i : Fin n, ((∏ j ∈ Finset.Iio i, Mf (σ j)) *
              (∏ k ∈ Finset.Ioi i, Mft (σ k))) * (κ (σ i) * Δbar ^ (N (σ i) - NF) * Δ ^ NF)
              = K * Δ ^ NF := by
          intro Δ
          rw [← hσ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        have hKnn : ∀ (hκ : ∀ i, 0 ≤ κ i) (hMft : ∀ i, 0 ≤ Mft i), 0 ≤ K := by
          intro hκ hMft
          rw [← hσ]
          refine Finset.sum_nonneg fun i _ => ?_
          have hMf0 : ∀ i, 0 ≤ Mf i := fun i =>
            (abs_nonneg _).trans (hMf i x0 (Metric.mem_closedBall_self hΔbar.le))
          refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (hκ _)) (Real.rpow_nonneg hΔbar.le _)
          · exact Finset.prod_nonneg fun _ _ => hMf0 _
          · exact Finset.prod_nonneg fun _ _ => hMft _
        obtain ⟨⟨i0, hi0⟩, _⟩ := hNF
        have hΔbarmem : Δbar ∈ Set.Ioc (0:ℝ) Δbar := ⟨hΔbar, le_rfl⟩
        constructor
        · intro hacc hmb
          have hbound : ∀ Δ ∈ Set.Ioc 0 Δbar,
              |(∏ i, f i x0) - ∏ i, fm i Δ x0| ≤ K * Δ ^ NF := by
            intro Δ hΔ
            rw [← hfin Δ]
            apply key (fun i => f i x0) (fun i => fm i Δ x0) σ Mf Mft (fun i => κ i * Δbar ^ (N i - NF) * Δ ^ NF)
            · intro i; exact hMf i x0 (Metric.mem_closedBall_self hΔbar.le)
            · intro i; exact hmb i Δ hΔ
            · intro i
              exact ((hacc i).2.2 Δ hΔ).trans (hdel i Δ hΔ (hacc i).2.1)
          refine ⟨hbound, K, ?_, ?_, hbound⟩
          · rw [← hi0]; exact (hacc i0).1
          · exact hKnn (fun i => (hacc i).2.1)
              (fun i => (abs_nonneg _).trans (hmb i Δbar hΔbarmem))
        · intro hacc hmb
          have hbound : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
              |(∏ i, f i x) - ∏ i, fm i Δ x| ≤ K * Δ ^ NF := by
            intro Δ hΔ x hx
            rw [← hfin Δ]
            apply key (fun i => f i x) (fun i => fm i Δ x) σ Mf Mft (fun i => κ i * Δbar ^ (N i - NF) * Δ ^ NF)
            · intro i; exact hMf i x (Metric.closedBall_subset_closedBall hΔ.2 hx)
            · intro i; exact hmb i Δ hΔ x hx
            · intro i
              exact ((hacc i).2.2 Δ hΔ x hx).trans (hdel i Δ hΔ (hacc i).2.1)
          refine ⟨hbound, K, ?_, ?_, hbound⟩
          · rw [← hi0]; exact (hacc i0).1
          · exact hKnn (fun i => (hacc i).2.1)
              (fun i => (abs_nonneg _).trans (hmb i Δbar hΔbarmem x0
                (Metric.mem_closedBall_self hΔbar.le)))
