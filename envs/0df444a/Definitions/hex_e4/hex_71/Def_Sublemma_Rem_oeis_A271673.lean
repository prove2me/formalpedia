-- Prove2me | Definitions.hex_e4.hex_71.Def_Sublemma_Rem_oeis_A271673
-- name    : Sublemma_Rem_oeis_A271673
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:26.437151+00:00
-- url     : https://prove2.me/theorems/e471714d-968e-5570-94a2-6eb147560cde
-- title:
--   Helpers for oeis:A271673
-- statement:
--   Lean definitions for Sublemma.OEIS.oeis_a271673.
--
--   Source: https://oeis.org/A271673
-- source:
--   https://oeis.org/A271673

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The excursion counts listed by OEIS A271673. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 180
  | 3 => 5760
  | 4 => 355860
  | 5 => 24226560
  | 6 => 1923670800
  | 7 => 169658496000
  | 8 => 16291413249300
  | 9 => 1674631754611200
  | 10 => 181989927592033680
  | 11 => 20709782925396364800
  | 12 => 2449425950787336166800
  | 13 => 299337868552812779289600
  | 14 => 37621311095831818078152000
  | _ => 0

end Problem


