-- Prove2me | Definitions.hex_54.hex_37.Def_Sublemma_Rem_mo_46039
-- name    : Sublemma_Rem_mo_46039
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:07.0813+00:00
-- url     : https://prove2.me/theorems/5437adf1-dfae-513d-a00d-77cac99356af
-- title:
--   Helpers for mo:46039
-- statement:
--   Lean definitions for MO 46039: the curve y^2 = x^3 - x over F_5, its j-invariant and the endomorphism i.
--
--   Source: https://mathoverflow.net/questions/46039
-- source:
--   https://mathoverflow.net/questions/46039

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Affine points of y^2 = x^3 - x over F_5. -/
def onE (p : ZMod 5 × ZMod 5) : Prop := p.2 ^ 2 = p.1 ^ 3 - p.1

/-- The map i(x,y) = (-x, 2y). -/
def iMap (p : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 := (-p.1, 2 * p.2)

end Problem


