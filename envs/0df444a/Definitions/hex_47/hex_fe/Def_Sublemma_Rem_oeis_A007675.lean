-- Prove2me | Definitions.hex_47.hex_fe.Def_Sublemma_Rem_oeis_A007675
-- name    : Sublemma_Rem_oeis_A007675
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:56:58.506567+00:00
-- url     : https://prove2.me/theorems/47fe70a8-43eb-5270-a04b-0d8cefe55ac6
-- title:
--   Helpers for oeis:A007675
-- statement:
--   Lean definitions for A007675: Numbers m such that m, m+1 and m+2 are squarefree..
--
--   Source: https://oeis.org/A007675
-- source:
--   https://oeis.org/A007675

import Mathlib

set_option autoImplicit false

namespace Problem

def primorial (p : ℕ) : ℕ :=
  (Finset.filter (fun q => Nat.Prime q) (Finset.range (p + 1))).prod id

end Problem


