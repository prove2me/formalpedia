-- Prove2me | Definitions.hex_2c.hex_40.Def_DirichletLZerosOnLine
-- name    : DirichletLZerosOnLine
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T03:59:29.903075+00:00
-- url     : https://prove2.me/theorems/2c40d404-9db0-52f8-ad1b-44150e7bf883
-- title:
--   Critical-line zero condition for Dirichlet L-functions in the strip
-- statement:
--   For every modulus $N \ge 1$, Dirichlet character $\chi$ modulo $N$, and complex number $s$ in the critical strip with $0 < \operatorname{Re}(s) < 1$ such that $L(\chi, s) = 0$, we have:
--
--   $$\operatorname{Re}(s) = \frac{1}{2}.$$
--
--   This predicate expresses the generalized Riemann Hypothesis critical-line condition for Dirichlet L-functions on the open critical strip.

import Mathlib

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2


