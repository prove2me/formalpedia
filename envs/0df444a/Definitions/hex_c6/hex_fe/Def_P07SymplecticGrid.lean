-- Prove2me | Definitions.hex_c6.hex_fe.Def_P07SymplecticGrid
-- name    : P07SymplecticGrid
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T15:30:51.538806+00:00
-- url     : https://prove2.me/theorems/c6fe5697-9b0a-52c9-8525-b505bacaa0fe
-- title:
--   The standard symplectic form on a four-dimensional vector space over F2
-- statement:
--   The four-dimensional vector space over $\mathbb F_2$ and its standard alternating bilinear form.
-- source:
--   P07 research event P07:v3:20261205T103030Z:01, symplectic-grid factorization step; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace P07Segre

abbrev F2 := ZMod 2
abbrev FourSpace := Fin 4 → F2

/-- The standard alternating form with pairings 0--3 and 1--2. -/
def symp (x y : FourSpace) : F2 :=
  x 0 * y 3 + x 3 * y 0 + x 1 * y 2 + x 2 * y 1

end P07Segre


