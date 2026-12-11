-- Prove2me | solution 1 for WignerMomentMagic.T02_sumNeg_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:50:41.104159+00:00
-- url     : https://prove2.me/submissions/65c6a46e-2fcc-4c2e-9853-434b823e54d1

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (xs : List Int) : 0 ≤ sumNeg xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [sumNeg]
    cases Int.decLt x 0 with
    | isTrue h => simp only [h, ↓reduceIte]; omega
    | isFalse h => simp only [h, ↓reduceIte]; omega
