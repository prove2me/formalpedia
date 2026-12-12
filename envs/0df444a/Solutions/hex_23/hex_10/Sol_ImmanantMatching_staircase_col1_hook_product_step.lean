-- Prove2me | solution 1 for ImmanantMatching.staircase_col1_hook_product_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:55:26.096135+00:00
-- url     : https://prove2.me/submissions/f72a21fc-ff36-4996-8621-af87eb278aa1

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Theorems.hex_82.hex_37.Thm_ImmanantMatching_col1TopProd_telescope

open ImmanantMatching

theorem solution (s w : Nat) :
    col1HookProd s (w + 1) = col1HookProd s w * (2 * (w + 1) * (2 * w + 2 * s + 1)) := by
  unfold col1HookProd
  simp only [col1TailProd]
  have ht := col1TopProd_telescope s w
  calc col1TopProd s (w + 1) * (col1TailProd w * (2 * w + 1) * (2 * w + 2))
      = (col1TopProd s (w + 1) * (2 * w + 1)) * col1TailProd w * (2 * w + 2) := by grind
    _ = (col1TopProd s w * (2 * w + 2 * s + 1)) * col1TailProd w * (2 * w + 2) := by rw [ht]
    _ = col1TopProd s w * col1TailProd w * (2 * (w + 1) * (2 * w + 2 * s + 1)) := by grind
