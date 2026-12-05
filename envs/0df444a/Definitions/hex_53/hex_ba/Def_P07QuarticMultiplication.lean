-- Prove2me | Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication
-- name    : P07QuarticMultiplication
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T16:34:49.795567+00:00
-- url     : https://prove2.me/theorems/53ba694a-015e-5104-a028-ae976a7af5ec
-- title:
--   Homogeneous quartic multiplication in an eight-variable square-zero algebra
-- statement:
--   The squarefree-basis multiplication matrix for a homogeneous quartic over the field with two elements.
-- source:
--   Degree-block upper bound for the P07 square-zero algebra model; background research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace P07GlobalUpper

abbrev F2 := ZMod 2
abbrev Support := Finset (Fin 8)

/-- Multiplication by a homogeneous squarefree quartic in the square-zero basis. -/
def multiplication (f : Support → F2) : Matrix Support Support F2 :=
  fun output input =>
    if input ⊆ output ∧ (output \ input).card = 4 then f (output \ input) else 0

end P07GlobalUpper


