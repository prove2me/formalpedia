-- Prove2me | solution 1 for WignerMomentMagic.T01_l1_norm_eq_raw_plus_two_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:50:29.698381+00:00
-- url     : https://prove2.me/submissions/3ca6f029-00c1-4880-9bdb-386c6512e620

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (xs : List Int) :
    sumAbs xs = sumRaw xs + 2 * sumNeg xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumAbs, sumRaw, sumNeg]
    cases Int.decLt x 0 with
    | isTrue h => simp only [h, ↓reduceIte]; omega
    | isFalse h => simp only [h, ↓reduceIte]; omega
