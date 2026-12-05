-- Prove2me | solution 1 for Helfgott.etaPlus_sq_log_spec_of_decomp_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T11:20:11.987933+00:00
-- url     : https://prove2.me/submissions/cd077945-40b2-4bd7-a670-29e7c76516d7

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib

open Real MeasureTheory
open scoped BigOperators Classical

theorem solution {x : ℝ}
    (h : ∃ A B C0 C1 Q0 Q1 : ℝ,
      (∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)) =
        Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1) :
    (∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)) =
      Real.log x * Classical.choose h +
        Classical.choose (Classical.choose_spec h) +
        2 * Real.log x * Classical.choose (Classical.choose_spec (Classical.choose_spec h)) +
        2 * Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec h))) +
        Real.log x * Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec h)))) +
        Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec h))))) := by
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec h)))))
