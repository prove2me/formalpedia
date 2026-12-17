-- Prove2me | Definitions.hex_88.hex_3e.Def_Sublemma_Rem_wikipedia_square_packing_in_a_square
-- name    : Sublemma_Rem_wikipedia_square_packing_in_a_square
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:51.659405+00:00
-- url     : https://prove2.me/theorems/883e6673-c654-5cff-8147-f04b3466f7f1
-- title:
--   Helpers for wikipedia:square-packing-in-a-square
-- statement:
--   Lean definitions for Twelve axis-aligned squares need side length four.
--
--   Source: https://en.wikipedia.org/wiki/Square_packing_in_a_square
-- source:
--   https://en.wikipedia.org/wiki/Square_packing_in_a_square

import Mathlib

set_option autoImplicit false

namespace Problem

def fits (a : ℝ) (p : Fin 12 → ℝ × ℝ) : Prop :=
  (∀ i, 0 ≤ (p i).1 ∧ (p i).1 + 1 ≤ a ∧
        0 ≤ (p i).2 ∧ (p i).2 + 1 ≤ a) ∧
  (∀ i j, i ≠ j → 1 ≤ |(p i).1 - (p j).1| ∨ 1 ≤ |(p i).2 - (p j).2|)

end Problem


