-- Prove2me | Definitions.hex_4a.hex_17.Def_Sublemma_Rem_mo_254698
-- name    : Sublemma_Rem_mo_254698
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:14.485256+00:00
-- url     : https://prove2.me/theorems/4a17443b-d526-5741-9dd0-958bd0704003
-- title:
--   Helpers for mo:254698
-- statement:
--   Lean definitions for MO 254698: the maps g1, g2 act on the surface x*y - z^2 + 1 = 0 in Z^3.
--
--   Source: https://mathoverflow.net/questions/254698
-- source:
--   https://mathoverflow.net/questions/254698

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The first generator g1(x,y,z) = (y,x,-z). -/
def g1 (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.2.1, p.1, -p.2.2)

/-- The second generator g2(x,y,z) = (y,x+y+2z,-y-z). -/
def g2 (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.2.1, p.1 + p.2.1 + 2 * p.2.2, -p.2.1 - p.2.2)

/-- The surface V = {(x,y,z) | x*y - z^2 + 1 = 0}. -/
def V : Set (ℤ × ℤ × ℤ) := {p | p.1 * p.2.1 - p.2.2 ^ 2 + 1 = 0}

end Problem


