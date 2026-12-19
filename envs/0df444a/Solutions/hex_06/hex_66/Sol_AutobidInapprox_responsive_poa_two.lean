-- Prove2me | solution 1 for AutobidInapprox.responsive_poa_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:46:44.132909+00:00
-- url     : https://prove2.me/submissions/836fb38f-1f50-46da-be11-159cbcc3ca49

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_4c.hex_e4.Thm_AutobidInapprox_seq_poa_two
import Theorems.hex_69.hex_91.Thm_AutobidInapprox_seq_welfare_le_opt

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (α β μ : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsResponsive T α β μ m x) :
    I.optAllocWelfare ≤ 2 * I.seqWelfare T x + Fintype.card N * β ∧
      I.seqWelfare T x ≤ I.optAllocWelfare :=
  ⟨seq_poa_two I hv T β m x h.1, seq_welfare_le_opt I T h.1.1 m x h.1.2.1⟩
