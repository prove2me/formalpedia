-- Prove2me | solution 1 for AutobidInapprox.seq_poa_cap_min_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:30:29.320576+00:00
-- url     : https://prove2.me/submissions/d43b3d88-7cb3-41d1-ad82-be059b6f962c

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_dc.hex_40.Thm_AutobidInapprox_seq_welfare_loss_le_revenue_cap
import Theorems.hex_6c.hex_f5.Thm_AutobidInapprox_seq_revenue_le_welfare_add_min_slack

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.seqWelfare T x + (I.M - 1) *
        ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  have hR := seq_revenue_le_welfare_add_min_slack I hv T β m x hseq
  obtain ⟨hT, hauc, -⟩ := hseq
  have hL := seq_welfare_loss_le_revenue_cap I hv T hT m x hauc
  obtain i0 := Classical.arbitrary N
  have hM1 : 1 ≤ I.M := by
    obtain ⟨hm, -, -, -⟩ := hauc 1 (Finset.mem_Icc.2 ⟨le_rfl, hT⟩)
    exact le_trans (hm i0).1 (hm i0).2
  have hM0 : 0 ≤ I.M - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left hR hM0
  nlinarith
