-- Prove2me | solution 1 for AutobidInapprox.seq_poa_spread_min_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:35:15.414911+00:00
-- url     : https://prove2.me/submissions/4576e8ae-3217-4acd-bbba-a6581d5c3a9e

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_d3.hex_a5.Thm_AutobidInapprox_seq_welfare_loss_le_revenue_spread
import Theorems.hex_6c.hex_f5.Thm_AutobidInapprox_seq_revenue_le_welfare_add_min_slack

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (κ : ℝ)
    (hκ1 : 1 ≤ κ) (hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') :
    κ * I.optAllocWelfare ≤
      (2 * κ - 1) * I.seqWelfare T x + (κ - 1) *
        ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  have hR := seq_revenue_le_welfare_add_min_slack I hv T β m x hseq
  obtain ⟨hT, hauc, -⟩ := hseq
  have hL := seq_welfare_loss_le_revenue_spread I hv T hT m x hauc κ hκ
  have hc0 : 0 ≤ κ - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left hR hc0
  nlinarith
