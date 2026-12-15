-- Prove2me | solution 1 for Helfgott.a1_piece_11_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:05:01.878264+00:00
-- url     : https://prove2.me/submissions/cc1bca76-4682-4bef-98e0-e11e699208bf

import Theorems.hex_00.hex_4f.Thm_Helfgott_a1_tail_29_v12

open Real
open TernaryGoldbach.MinorArcs

theorem solution {L : ℝ} (haL : (52 : ℝ) ≤ L) (hLb : L ≤ 70) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  exact Helfgott.a1_tail_29_v12 (by linarith)
