-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_overbidders_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:36:49.6848+00:00
-- url     : https://prove2.me/submissions/d0e5891f-3517-482c-9591-a81cf36e59c4

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_fc.hex_ca.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_welfare

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.optAllocWelfare - I.seqWelfare T x ≤
      ∑ i, (if ∃ t ∈ Finset.Icc 1 T, 1 < m t i
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  have hW := seq_welfare_loss_le_inefficient_winners_welfare I hv T β m x hseq
  obtain ⟨hT, hauc, -⟩ := hseq
  have hTpos : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  refine hW.trans (Finset.sum_le_sum fun i _ => ?_)
  have hA : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β := by
    have : 0 ≤ ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j :=
      Finset.sum_nonneg fun t ht => Finset.sum_nonneg fun j _ =>
        mul_nonneg ((hauc t ht).2.1 i j).1 (hv i j)
    have := mul_nonneg hTpos this
    linarith
  split_ifs with hex hm hm
  · exact le_rfl
  · exfalso
    obtain ⟨t, ht, j, hpos, hlt⟩ := hex
    apply hm
    refine ⟨t, ht, ?_⟩
    have hmt := (hauc t ht).1
    obtain ⟨i', -, hi'⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i' => I.val i' j)
    have htop := (hauc t ht).2.2.1 i j hpos i'
    unfold Instance.bid at htop
    rw [hi'] at hlt
    by_contra hcon
    push Not at hcon
    have h1 : I.val i' j ≤ m t i' * I.val i' j := by nlinarith [(hmt i').1, hv i' j]
    have h2 : m t i * I.val i j ≤ I.val i j := by nlinarith [hv i j]
    linarith
  · exact hA
  · exact le_rfl
