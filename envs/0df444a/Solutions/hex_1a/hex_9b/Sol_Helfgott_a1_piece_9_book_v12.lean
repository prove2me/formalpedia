-- Prove2me | solution 1 for Helfgott.a1_piece_9_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:04:55.690791+00:00
-- url     : https://prove2.me/submissions/5b1f418c-2285-47a2-a562-868d36754b4a

import Theorems.hex_00.hex_4f.Thm_Helfgott_a1_tail_29_v12

open Real
open TernaryGoldbach.MinorArcs

theorem solution {L : ℝ} (haL : (34 : ℝ) ≤ L) (hLb : L ≤ 41) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  exact Helfgott.a1_tail_29_v12 (by linarith)
