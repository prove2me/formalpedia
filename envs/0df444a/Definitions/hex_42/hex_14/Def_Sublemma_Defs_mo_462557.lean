-- Prove2me | Definitions.hex_42.hex_14.Def_Sublemma_Defs_mo_462557
-- name    : Sublemma_Defs_mo_462557
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:18.075165+00:00
-- url     : https://prove2.me/theorems/421425e1-a2a8-5110-8a94-b7d073a042f6
-- title:
--   Definitions for A closed six-segment path through the cube vertices
-- statement:
--   Supporting definitions for A closed six-segment path through the cube vertices.
-- source:
--   https://mathoverflow.net/questions/462557

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Sublemma.Defs.mo_462557
abbrev Point := ℚ × ℚ × ℚ

def pointOn (v : Fin 7 → Point) (i : Fin 6) (t : ℚ) : Point :=
  let a := v i.castSucc
  let b := v i.succ
  (a.1 + t*(b.1-a.1), a.2.1 + t*(b.2.1-a.2.1), a.2.2 + t*(b.2.2-a.2.2))
end Sublemma.Defs.mo_462557


