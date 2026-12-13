-- Prove2me | solution 1 for Helfgott.b_numeric_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T05:16:04.168729+00:00
-- url     : https://prove2.me/submissions/899a03a4-df46-40b2-ad51-1f10c2d7cac1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
import Theorems.hex_b8.hex_e5.Thm_Helfgott_b_piece_0_book
import Theorems.hex_cf.hex_e2.Thm_Helfgott_b_piece_1_book
import Theorems.hex_ba.hex_4d.Thm_Helfgott_b_piece_2_book
import Theorems.hex_20.hex_0c.Thm_Helfgott_b_piece_3_book
import Theorems.hex_73.hex_0c.Thm_Helfgott_b_piece_4_book
import Theorems.hex_63.hex_9a.Thm_Helfgott_b_piece_5_book
import Theorems.hex_67.hex_c5.Thm_Helfgott_b_piece_6_book
import Theorems.hex_68.hex_82.Thm_Helfgott_b_piece_asym_book
open TernaryGoldbach.MinorArcs
open Real

theorem solution {L : ℝ} (hL : 15.6 ≤ L) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by
  rcases le_or_gt L 17 with hp0 | hp0
  · exact Helfgott.b_piece_0_book (by linarith) hp0
  rcases le_or_gt L 18.78 with hp1 | hp1
  · exact Helfgott.b_piece_1_book (by linarith) hp1
  rcases le_or_gt L 21 with hp2 | hp2
  · exact Helfgott.b_piece_2_book (by linarith) hp2
  rcases le_or_gt L 25 with hp3 | hp3
  · exact Helfgott.b_piece_3_book (by linarith) hp3
  rcases le_or_gt L 30 with hp4 | hp4
  · exact Helfgott.b_piece_4_book (by linarith) hp4
  rcases le_or_gt L 40 with hp5 | hp5
  · exact Helfgott.b_piece_5_book (by linarith) hp5
  rcases le_or_gt L 55 with hp6 | hp6
  · exact Helfgott.b_piece_6_book (by linarith) hp6
  exact Helfgott.b_piece_asym_book (by linarith)
