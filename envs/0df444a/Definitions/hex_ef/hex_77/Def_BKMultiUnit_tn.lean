-- Prove2me | Definitions.hex_ef.hex_77.Def_BKMultiUnit_tn
-- name    : BKMultiUnit_tn
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:35.109944+00:00
-- url     : https://prove2.me/theorems/ef774beb-3dd7-5e6c-9d79-a78e3d11de58
-- title:
--   $t_n=\lceil(e^{1/e}-1)n+1.05\ln n\rceil$
-- statement:
--   The number of added buyers in the upper bound of Theorem 3.2 and in Lemmas E.2–E.6:
--   $$t_n\triangleq\left\lceil\left(e^{1/e}-1\right)n+1.05\ln n\right\rceil,$$
--   a natural number (ceiling of a positive real for $n\ge1$).
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Theorem 3.2, p. 13; Lemmas E.2–E.6, pp. 38–43

import Mathlib

namespace BKMultiUnit

/-- The number of added buyers of the upper bound, `t_n ≜ ⌈(e^{1/e} − 1) n + 1.05 ln n⌉`
(Babaioff, Feng and Luo, arXiv:2602.11959v1, Theorem 3.2, p. 13, and Lemmas E.2–E.6,
pp. 38–43 (PDF pp. 38–43)).

Formalization Note. `Nat.ceil` of the real number; used for `n ≥ 594` (and `n ≥ 1` in Theorem 3.2),
where the argument is positive and `Real.log n` is the natural logarithm of a positive number. -/
noncomputable def tn (n : ℕ) : ℕ :=
  ⌈(Real.exp (1 / Real.exp 1) - 1) * n + 1.05 * Real.log n⌉₊

end BKMultiUnit


