-- Prove2me | Definitions.hex_4d.hex_be.Def_Sublemma_Rem_mo_327692
-- name    : Sublemma_Rem_mo_327692
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:03.37706+00:00
-- url     : https://prove2.me/theorems/4dbe7a31-b638-5d70-bdf7-1071a75d0fce
-- title:
--   Helpers for mo:327692
-- statement:
--   Lean definitions for Words that reduce to the identity in a rank-two Coxeter group.
--
--   Source: https://mathoverflow.net/questions/327692
-- source:
--   https://mathoverflow.net/questions/327692

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- The two generators of the rank-two Coxeter group, realized in the dihedral group of
order 6 as two reflections. -/
def gen (i : Fin 2) : DihedralGroup 3 := DihedralGroup.sr ((i : ℕ) : ZMod 3)

end Problem


