-- Prove2me | solution 1 for AutobidInapprox.seq_poa_value_ratio_min_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:35:31.2959+00:00
-- url     : https://prove2.me/submissions/46821c78-2cd9-4227-b42b-307dace872d6

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_db.hex_88.Thm_AutobidInapprox_seq_welfare_loss_le_revenue_value_ratio
import Theorems.hex_6c.hex_f5.Thm_AutobidInapprox_seq_revenue_le_welfare_add_min_slack

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare ≤
      (2 * ρ - 1) * I.seqWelfare T x + (ρ - 1) *
        ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  have hR := seq_revenue_le_welfare_add_min_slack I hv T β m x hseq
  obtain ⟨hT, hauc, -⟩ := hseq
  have hL := seq_welfare_loss_le_revenue_value_ratio I hv T hT m x hauc ρ hρ1 hρ
  have hc0 : 0 ≤ ρ - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left hR hc0
  nlinarith
