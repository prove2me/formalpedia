-- Prove2me | Definitions.hex_17.hex_1b.Def_Sublemma_Rem_mo_165108
-- name    : Sublemma_Rem_mo_165108
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:42.103461+00:00
-- url     : https://prove2.me/theorems/171bc869-b32c-5f7a-a642-90bcf578ac19
-- title:
--   Helpers for mo:165108
-- statement:
--   Lean definitions for The curve (x+y+z)^3 = 27 x y z.
--
--   Source: https://mathoverflow.net/questions/165108
-- source:
--   https://mathoverflow.net/questions/165108

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The polynomial `F(x,y,z) = (x+y+z)^3 - 27 x y z`. -/
def F (x y z : ℂ) : ℂ := (x + y + z) ^ 3 - 27 * x * y * z

end Problem


