-- Prove2me | solution 2 for OV96.sumSqFst_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:15:39.914708+00:00
-- url     : https://prove2.me/submissions/bbbfc89b-582e-46c0-b7d9-c3c30578a802

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Theorems.hex_16.hex_e9.Thm_OV96_int_sq_nonneg

open OV96

theorem solution (xs : List (Int × Int)) : 0 ≤ sumSqFst xs := by
  induction xs with
  | nil => simp only [sumSqFst]; omega
  | cons p tl ih =>
    rcases p with ⟨u, _⟩
    simp only [sumSqFst]
    have := int_sq_nonneg u
    omega
