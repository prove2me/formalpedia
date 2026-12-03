-- Prove2me | solution 1 for ImprovedSteinerForest.Main.good_block_coefficients_nonneg
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:39:40.147192+00:00
-- url     : https://prove2.me/submissions/aa074842-7e4f-4e10-a0e4-0bf2588ab361
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
import Theorems.hex_33.hex_7a.Thm_ImprovedSteinerForest_Main_large_block_coefficients_nonneg
import Theorems.hex_9d.hex_3d.Thm_ImprovedSteinerForest_Main_good_block_coefficients_finite
import Lean.Elab.Tactic.Omega

open ImprovedSteinerForest.Main.Certificate

theorem solution (n j : ℕ) (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : 2 * j ≤ n) :
    0 ≤ cG n j := by
  by_cases hmax : n ≤ 82
  · exact ImprovedSteinerForest.Main.good_block_coefficients_finite n j hn hmax hj hjn
  · exact ImprovedSteinerForest.Main.large_block_coefficients_nonneg.1 n j (by omega) hj hjn
