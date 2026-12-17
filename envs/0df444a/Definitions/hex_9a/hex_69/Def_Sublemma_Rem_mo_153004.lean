-- Prove2me | Definitions.hex_9a.hex_69.Def_Sublemma_Rem_mo_153004
-- name    : Sublemma_Rem_mo_153004
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:38.981956+00:00
-- url     : https://prove2.me/theorems/9a69e599-645b-55bd-84f5-e25143ea8514
-- title:
--   Helpers for mo:153004
-- statement:
--   Lean definitions for Sublemma.MO.mo_153004.
--
--   Source: https://mathoverflow.net/questions/153004
-- source:
--   https://mathoverflow.net/questions/153004

import Mathlib

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace Problem

/-- Reflection formula for the upper half-plane Green function, evaluated at a
boundary-normal coordinate (t) varying inward from the origin. -/
noncomputable def green (x y t : ℝ) : ℝ :=
  (Real.log (x^2 + (y + t)^2) - Real.log (x^2 + (y - t)^2)) / (4 * Real.pi)

end Problem


