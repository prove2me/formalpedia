-- Prove2me | Definitions.hex_c3.hex_a0.Def_PrimitiveDirichletLZerosOnLine
-- name    : PrimitiveDirichletLZerosOnLine
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T04:01:09.111543+00:00
-- url     : https://prove2.me/theorems/c3a09d6d-8f4d-5bad-8c14-4d4dfbe377e8
-- title:
--   Critical-line zero condition for primitive Dirichlet L-functions
-- statement:
--   For every modulus N ≥ 1, primitive Dirichlet character χ modulo N, and complex number s in the critical strip (0 < Re(s) < 1) such that L(χ, s) = 0, we have Re(s) = 1/2.

import Mathlib

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2


