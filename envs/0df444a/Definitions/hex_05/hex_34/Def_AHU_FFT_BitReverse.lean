-- Prove2me | Definitions.hex_05.hex_34.Def_AHU_FFT_BitReverse
-- name    : AHU_FFT_BitReverse
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:44.244402+00:00
-- url     : https://prove2.me/theorems/05348674-a689-5c5e-905c-0ab12b30330f
-- title:
--   The k-bit reversal rev(j) (Lemma 7.2, p. 259)
-- statement:
--   For $0\le j<2^k$ with binary representation $[d_0d_1\cdots d_{k-1}]$ (i.e. $j=\sum_{i=0}^{k-1}d_{k-1-i}2^i$, footnote p. 259), $\mathrm{rev}(j)$ is the integer with binary representation $[d_{k-1}d_{k-2}\cdots d_0]$: bit $i$ of $j$ becomes bit $k-1-i$. For $k=3$: $\mathrm{rev}(0),\dots,\mathrm{rev}(7)=0,4,2,6,1,5,3,7$ (Example 7.1).
--
--   **Formalization Note** The word length $k$ is an explicit argument; for $j\ge2^k$ only the low $k$ bits are read (the book uses $\mathrm{rev}$ only on $0\le j<2^k$).
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 7.2, p. 259

import Mathlib

/-!
The bit-reversal function `rev` — Aho, Hopcroft & Ullman, *The Design and Analysis of Computer
Algorithms* (1974), Lemma 7.2, p. 259 (with its footnote).

For `0 ≤ j < 2^k` let `[d₀ d₁ ⋯ d_{k-1}]` be the binary representation of `j`, i.e.
`j = ∑_{i=0}^{k-1} d_{k-1-i} 2^i` (footnote, p. 259: `d₀` is the most significant bit), and let
`rev(j)` be the integer whose binary representation is `[d_{k-1} d_{k-2} ⋯ d₀]`.  Equivalently,
bit `i` of `j` becomes bit `k-1-i` of `rev(j)`.  For `n = 8` (`k = 3`) the list
`rev(0), …, rev(7)` is `0, 4, 2, 6, 1, 5, 3, 7` (Example 7.1, p. 260).

The word length `k` is an explicit argument (the book fixes `n = 2^k`).  For `j ≥ 2^k` only the
low `k` bits of `j` are read; the book applies `rev` only to `0 ≤ j < 2^k`.
-/

namespace AHU.FFT

/-- `bitRev k j = rev(j)` for `k`-bit integers `j` (p. 259): bit `i` of `j` (`0 ≤ i < k`)
contributes `2^{k-1-i}`. -/
def bitRev (k j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if j.testBit i then 2 ^ (k - 1 - i) else 0

end AHU.FFT


