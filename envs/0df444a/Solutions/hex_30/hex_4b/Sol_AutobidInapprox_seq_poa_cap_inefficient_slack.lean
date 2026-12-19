-- Prove2me | solution 1 for AutobidInapprox.seq_poa_cap_inefficient_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:14:16.92271+00:00
-- url     : https://prove2.me/submissions/5b41a75b-1b2b-4c51-9dfb-5159770904b6

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_e3.hex_83.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_cap

noncomputable section
open Classical
open AutobidInapprox

private lemma spci_aux {N : Type} [Fintype N] (M OPT Wel β : ℝ) (hM1 : 1 ≤ M)
    (p : N → Prop) (d1 d2 : DecidablePred p) (W : N → ℝ) (hW0 : ∀ i, 0 ≤ W i)
    (hsum : ∑ i, W i = Wel)
    (h : M * (OPT - Wel) ≤ (M - 1) * ∑ i, (@ite _ (p i) (d1 i) (W i + β) 0)) :
    M * OPT ≤ (2 * M - 1) * Wel + (M - 1) * β * ∑ i, (@ite _ (p i) (d2 i) (1 : ℝ) 0) := by
  obtain rfl : d1 = d2 := Subsingleton.elim _ _
  have hsplit : ∑ i, (if p i then W i + β else 0) =
      ∑ i, (if p i then W i else 0) + β * ∑ i, (if p i then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hle : ∑ i, (if p i then W i else 0) ≤ Wel := by
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact hW0 i
  rw [hsplit] at h
  have hM0 : 0 ≤ M - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left hle hM0
  nlinarith

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.seqWelfare T x +
        (I.M - 1) * β * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) then 1 else 0) := by
  have h := seq_welfare_loss_le_inefficient_winners_cap I hv T β m x hseq
  obtain ⟨hT, hauc, -⟩ := hseq
  obtain i0 := Classical.arbitrary N
  have hM1 : 1 ≤ I.M := by
    obtain ⟨hm, -, -, -⟩ := hauc 1 (Finset.mem_Icc.2 ⟨le_rfl, hT⟩)
    exact le_trans (hm i0).1 (hm i0).2
  refine spci_aux I.M I.optAllocWelfare (I.seqWelfare T x) β hM1 _ _ _
    (fun i => (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j) ?_ ?_ h
  · intro i
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht => Finset.sum_nonneg fun j _ => ?_)
    obtain ⟨-, hx, -, -⟩ := hauc t ht
    exact mul_nonneg (hx i j).1 (hv i j)
  · simp only [Instance.seqWelfare]
    rw [← Finset.mul_sum, Finset.sum_comm]
