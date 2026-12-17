-- Prove2me | Definitions.hex_3d.hex_2f.Def_Sublemma_Rem_mo_171803
-- name    : Sublemma_Rem_mo_171803
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:45.701664+00:00
-- url     : https://prove2.me/theorems/3d2f262a-699b-5d6a-8efc-1ea75d163240
-- title:
--   Helpers for mo:171803
-- statement:
--   Lean definitions for Six right circular cones in each cube of a periodic packing.
--
--   Source: https://mathoverflow.net/questions/171803/packing-space-by-cones-translates-best
-- source:
--   https://mathoverflow.net/questions/171803/packing-space-by-cones-translates-best

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Point := Fin 3 → ℝ
abbrev Cell := Fin 3 → ℤ
abbrev Label := Cell × Fin 3 × Bool

def height (i : Fin 3) (b : Bool) (x : Point) : ℝ :=
  if b then x i else -x i

def cone (i : Fin 3) (b : Bool) (x : Point) : Prop :=
  0 < height i b x ∧ height i b x < 1 ∧
    (∑ j ∈ Finset.univ.erase i, (x j)^2) < (height i b x)^2

def translated (c : Label) (x : Point) : Prop :=
  cone c.2.1 c.2.2 (fun j => x j - 2*(c.1 j : ℝ))

end Problem


