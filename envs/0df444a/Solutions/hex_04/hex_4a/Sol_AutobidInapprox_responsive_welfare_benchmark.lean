-- Prove2me | solution 1 for AutobidInapprox.responsive_welfare_benchmark
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:48:02.523569+00:00
-- url     : https://prove2.me/submissions/38bf7231-16f3-495e-b100-19046595aa1b

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_0e.hex_26.Thm_AutobidInapprox_responsive_sequence_exists
import Theorems.hex_06.hex_66.Thm_AutobidInapprox_responsive_poa_two

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (α β μ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    let W := {w | ∃ m x, I.IsResponsive T α β μ m x ∧ w = I.seqWelfare T x}
    W.Nonempty ∧ BddAbove W ∧ sSup W ≤ I.optAllocWelfare ∧
      I.optAllocWelfare ≤ 2 * sSup W + Fintype.card N * β ∧
      ∀ w ∈ W, I.optAllocWelfare ≤ 2 * w + Fintype.card N * β := by
  intro W
  obtain ⟨m, x, h⟩ := responsive_sequence_exists I hV hNR T hT α β μ hα hβ hμ0 hμ1
  have hne : W.Nonempty := ⟨_, m, x, h, rfl⟩
  have hub : ∀ w ∈ W, w ≤ I.optAllocWelfare := by
    rintro w ⟨m', x', h', rfl⟩; exact (responsive_poa_two I hV.1 T α β μ m' x' h').2
  have hlb : ∀ w ∈ W, I.optAllocWelfare ≤ 2 * w + Fintype.card N * β := by
    rintro w ⟨m', x', h', rfl⟩; exact (responsive_poa_two I hV.1 T α β μ m' x' h').1
  have hbdd : BddAbove W := ⟨_, hub⟩
  refine ⟨hne, hbdd, csSup_le hne hub, ?_, hlb⟩
  have hmem : I.seqWelfare T x ∈ W := ⟨m, x, h, rfl⟩
  have := le_csSup hbdd hmem
  have := hlb _ hmem
  linarith
