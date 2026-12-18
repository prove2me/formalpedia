-- Prove2me | Definitions.hex_cf.hex_94.Def_BoundedRandDistortion_IsStronglyConsistent
-- name    : BoundedRandDistortion_IsStronglyConsistent
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:45.864929+00:00
-- url     : https://prove2.me/theorems/cf943443-bb3e-52d4-a2a4-96ebf09ffb62
-- title:
--   Strongly $(\alpha,\beta)$-consistent biased metrics
-- statement:
--   A biased metric is strongly $(\alpha,\beta)$-consistent if $s_{a\succ b}\ge\beta$ implies $x_a-x_b\le\alpha R$ for all candidates $a,b$ (Definition 7.1).
-- source:
--   arXiv:2602.08871v2, Definition 7.1, PDF p. 33

import Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Definition 7.1 (PDF p. 33): the biased metric is strongly `(α, β)`-consistent if
`s_{a≻b} ≥ β` implies `x_a − x_b ≤ α R` for all candidates `a, b`. -/
def IsStronglyConsistent (E : Election V C) (B : BiasedVector C) (α β : ℝ) : Prop :=
  ∀ a b, β ≤ sPair E a b → B.x a - B.x b ≤ α * Rint E B

end BoundedRandDistortion


