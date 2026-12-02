-- Prove2me | Definitions.hex_53.hex_c9.Def_RiemannZetaZerosOnLineProp
-- name    : RiemannZetaZerosOnLineProp
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T02:46:14.12987+00:00
-- url     : https://prove2.me/theorems/53c94f79-c78c-58ed-be62-a050240b4bde
-- title:
--   Riemann zeta critical line predicate
-- statement:
--   Predicate asserting that every non-trivial zero $s \in \mathbb{C}$ of the Riemann zeta function—excluding the trivial zeros at negative even integers $s = -2(n+1)$ for $n \in \mathbb{N}$ and the pole at $s = 1$—satisfies:
--
--   $$\operatorname{Re}(s) = \frac{1}{2}.$$
--
--   This predicate captures the critical-line zero condition of the Riemann Hypothesis.

import Mathlib

def RiemannZetaZerosOnLineProp : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2


