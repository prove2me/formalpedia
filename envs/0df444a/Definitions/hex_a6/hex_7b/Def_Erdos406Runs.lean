-- Prove2me | Definitions.hex_a6.hex_7b.Def_Erdos406Runs
-- name    : Erdos406Runs
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-11-28T13:24:50.944042+00:00
-- url     : https://prove2.me/theorems/a67b0339-b33e-5eae-9ca3-1d50af60cf9a
-- title:
--   Maximal runs of 1s in a ternary digit list
-- statement:
--   For a natural number $m$, let $\mathrm{digits}_3(m)$ be its ternary digit list, written least significant digit first. This definition counts the number of maximal blocks of consecutive digits equal to $1$ in such a list. A block is a maximal interval of positions on which the digit is $1$; for example, the ternary expansion $256 = 100111_3$ has digit list $[1,1,1,0,0,1]$ and two maximal blocks of $1$s, while $4 = 11_3$ has one.
--
--   The count is defined by the recursion $r([])=0$, $r([a]) = 1$ if $a=1$ and $0$ otherwise, and
--   $$
--   r(a :: b :: \ell) = \begin{cases} 1 & \text{if } a=1 \text{ and } b\neq 1,\\ 0 & \text{otherwise,}\end{cases} + r(b::\ell).
--   $$
--   Thus $r$ counts the positions at which a block of $1$s ends, which is the number of maximal blocks of $1$s.
--
--   The statistic is used to split the exceptional powers of two in Erdős Problem 406 by the number of alternating blocks in their ternary expansion; a uniform bound on it is the structural input of the reduction to S-unit equations.
--
--   **Formalization Note** The definition is `Erdos406.oneRunCount : List ℕ → ℕ`; it acts on `Nat.digits 3 n`, whose entries are the ternary digits of $n$ from least to most significant.
-- source:
--   Erdős Problem 406, https://www.erdosproblems.com/406 (the statistic used in the bounded-run reduction of the finiteness question).

import Mathlib

namespace Erdos406

/-- The number of maximal blocks of consecutive `1`s in a list of ternary digits,
listed least significant digit first.  This is the number of maximal runs of the
digit `1` in the ternary expansion of a natural number. -/
def oneRunCount : List ℕ → ℕ
  | [] => 0
  | [a] => if a = 1 then 1 else 0
  | a :: b :: l => (if a = 1 ∧ b ≠ 1 then 1 else 0) + oneRunCount (b :: l)

end Erdos406


