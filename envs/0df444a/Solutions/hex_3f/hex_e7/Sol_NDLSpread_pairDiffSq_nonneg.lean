-- Prove2me | solution 1 for NDLSpread.pairDiffSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:18:32.072265+00:00
-- url     : https://prove2.me/submissions/ab01c919-341a-4ec4-8af4-e1a9b67dfb9f

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP
import Theorems.hex_d6.hex_ab.Thm_NDLSpread_pairDiffSqRow_nonneg

open NDLSpread

theorem solution (xs ys : List Int) : 0 ≤ pairDiffSq xs ys := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    dsimp [pairDiffSq]
    exact Int.add_nonneg (pairDiffSqRow_nonneg x ys) ih
