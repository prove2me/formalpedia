-- Prove2me | solution 1 for MixedPB.min_share_equal_split_le_mes_style
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:26:20.006893+00:00
-- url     : https://prove2.me/submissions/485757be-8a0d-46b6-bd2f-1b8033c9f16c

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Theorems.hex_92.hex_97.Thm_MixedPB_mes_style_payment_ge_min_equal_split

set_option autoImplicit false

namespace MixedPB.ESMSLemma
open MixedPB

lemma es_sum {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) (P₀ : Finset P) :
    ∑ i, equalSplitPayment I P₀ i = costSet I P₀ := by
  unfold equalSplitPayment costSet
  have h1 : ∀ i : Fin n, ∑ p ∈ P₀ ∩ I.approvals i, I.cost p / ((supporters I p).card : ℝ) =
      ∑ p ∈ P₀, if i ∈ supporters I p then I.cost p / ((supporters I p).card : ℝ) else 0 := by
    intro i
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [supporters]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun i => i ∈ supporters I p) = supporters I p := by
    ext i; simp
  rw [this, Finset.sum_const, nsmul_eq_mul]
  have hk : (0 : ℝ) < (supporters I p).card := by
    exact_mod_cast (I.support_nonempty p).card_pos
  field_simp

end MixedPB.ESMSLemma

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α B_MES : ℝ) (P₀ : Finset P)
    (hαB : α * I.budget + costSet I P₀ ≤ B_MES)
    (π π' b b' : Fin n → ℝ)
    (hES : IsEqualSplitPayment I P₀ π) (hMS : IsMESStylePayment I B_MES P₀ π')
    (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α π' b') (αES αMS : ℝ)
    (h : IsMinimumVoterBudgetShare I π b αES) (h' : IsMinimumVoterBudgetShare I π' b' αMS) :
    αES ≤ αMS := by
  rw [IsEqualSplitPayment] at hES
  subst hES
  obtain ⟨L, ⟨hL, -, -⟩, rfl⟩ := h
  obtain ⟨L', ⟨-, i1, hi1⟩, rfl⟩ := h'
  obtain ⟨⟨hb0, hbsum⟩, -⟩ := hb
  obtain ⟨-, L2, ⟨hL2, -⟩, hopt⟩ := hb'
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hc : 0 ≤ costSet I P₀ := Finset.sum_nonneg fun p _ => (I.cost_pos p).le
  have hsb : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb0 i
  have hBM : 0 ≤ B_MES := by linarith
  -- L ≤ B_MES / n
  have hLB : L ≤ B_MES / n := by
    have h1 := Finset.card_nsmul_le_sum Finset.univ
      (fun i => equalSplitPayment I P₀ i + b i) L (fun i _ => hL i)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
      MixedPB.ESMSLemma.es_sum, hbsum] at h1
    rw [le_div_iff₀ hn]; linarith
  have i0 : Fin n := ⟨0, I.n_pos⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => π' i + b i)
    ⟨i0, Finset.mem_univ _⟩
  have hmin : IsMinimumEndowment π' b (π' j + b j) :=
    ⟨fun i => hj i (Finset.mem_univ _), j, rfl⟩
  have h1 : π' j + b j ≤ L2 := hopt b _ ⟨hb0, hbsum⟩ hmin
  have h2 : L2 ≤ L' := hi1 ▸ hL2 i1
  have hpay := MixedPB.mes_style_payment_ge_min_equal_split I B_MES hBM P₀ π' hMS j
  have h3 : L ≤ π' j + b j := by
    rcases min_choice (equalSplitPayment I P₀ j) (B_MES / n) with hm | hm
    · rw [hm] at hpay; linarith [hL j]
    · rw [hm] at hpay; linarith [hb0 j]
  apply div_le_div_of_nonneg_right _ I.budget_pos.le
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
