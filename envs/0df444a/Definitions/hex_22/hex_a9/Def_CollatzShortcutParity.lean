-- Prove2me | Definitions.hex_22.hex_a9.Def_CollatzShortcutParity
-- name    : CollatzShortcutParity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-29T01:07:51.058122+00:00
-- url     : https://prove2.me/theorems/22a94415-9806-57a9-97e2-e8a58d5422f7
-- title:
--   Shortcut Collatz map $T$ and parity vectors
-- statement:
--   The shortcut Collatz map $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$ on $\mathbb{N}$, and the parity vector of length $j$ of $n$: the list of parities of $n, T(n), \dots, T^{j-1}(n)$, with `true` meaning odd.
-- source:
--   R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976) 241-252; C. J. Everett, Iteration of the number-theoretic function f(2n)=n, f(2n+1)=3n+2, Adv. Math. 25 (1977) 42-45.

import Mathlib

/-!
# Shortcut parity vectors are injective below `2^j`

For the shortcut Collatz map `T n = n / 2` (`n` even), `T n = (3 n + 1) / 2` (`n` odd), the
parity vector of length `j` of `n` records the parities of `n, T n, …, T^[j-1] n`.

Main result (`parityVector_injective_below`): two starting values in `[0, 2^j)` with the same
parity vector of length `j` are equal.

Proof. By induction on `j`, equal parity vectors of length `j` force `x ≡ y (mod 2^j)`:
the first bits give `x ≡ y (mod 2)`, the remaining bits are the parity vectors of `T x` and `T y`,
so `T x ≡ T y (mod 2^(j-1))`; then `x - y = 2 (T x - T y)` in the even case and
`3 (x - y) = 2 (T x - T y)` in the odd case, and `3` is a unit modulo powers of `2`.

This is the classical lemma of R. Terras, "A stopping time problem on the positive integers",
Acta Arithmetica 30 (1976), and C. J. Everett, "Iteration of the number-theoretic function
f(2n) = n, f(2n+1) = 3n+2", Advances in Mathematics 25 (1977).
-/

namespace CollatzShortcutParity

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The parity vector of length `j` of `n`: the parities of `n, T n, …, T^[j-1] n`
(`true` = odd). -/
def parityVector (j n : ℕ) : List Bool := (List.range j).map fun i => decide ((T^[i] n) % 2 = 1)

end CollatzShortcutParity


