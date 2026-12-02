-- Prove2me | Definitions.hex_c4.hex_63.Def_DirichletLNonvanishingRightOfHalf
-- name    : DirichletLNonvanishingRightOfHalf
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T03:59:14.768675+00:00
-- url     : https://prove2.me/theorems/c463a7fd-17c4-5f69-bcba-65bafa0bb2a2
-- title:
--   Nonvanishing of Dirichlet L-functions for Re(s) > 1/2
-- statement:
--   For every modulus N ≥ 1, Dirichlet character χ modulo N, and complex number s with Re(s) > 1/2 such that χ ≠ 1 or s ≠ 1, the Dirichlet L-function L(χ, s) is nonzero.

import Mathlib

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0


