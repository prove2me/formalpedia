-- Prove2me | Definitions.hex_f0.hex_48.Def_Sublemma_Rem_mo_31315
-- name    : Sublemma_Rem_mo_31315
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:02.219402+00:00
-- url     : https://prove2.me/theorems/f048063c-085e-5d5d-8412-073c91955023
-- title:
--   Helpers for mo:31315
-- statement:
--   Lean definitions for The unit square as a universal cover of diameter sqrt(2).
--
--   Source: https://mathoverflow.net/questions/31315
-- source:
--   https://mathoverflow.net/questions/31315

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Point := ℝ × ℝ

def sqDist (x y : Point) : ℝ := (x.1-y.1)^2+(x.2-y.2)^2

def box (a b : ℝ) : Set Point :=
  {x | a ≤ x.1 ∧ x.1 ≤ a+1 ∧ b ≤ x.2 ∧ x.2 ≤ b+1}

end Problem


