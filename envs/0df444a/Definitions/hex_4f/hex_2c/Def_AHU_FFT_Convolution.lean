-- Prove2me | Definitions.hex_4f.hex_2c.Def_AHU_FFT_Convolution
-- name    : AHU_FFT_Convolution
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:46.165104+00:00
-- url     : https://prove2.me/theorems/4f2c3e11-7e06-573b-a8c8-01c6de958080
-- title:
--   Convolution a ⊛ b, zero padding, and positive and negative wrapped convolutions (§7.1, pp. 254, 256)
-- statement:
--   For $a=[a_0,\dots,a_{n-1}]^T$, $b=[b_0,\dots,b_{n-1}]^T$ over a commutative ring, with $a_k=b_k=0$ for $k<0$ or $k\ge n$: the **convolution** $a\circledast b$ is the length-$2n$ vector $c$ with $c_i=\sum_{j=0}^{n-1}a_jb_{i-j}$ (so $c_{2n-1}=0$); the **positive wrapped convolution** is the length-$n$ vector $c_i=\sum_{j=0}^{i}a_jb_{i-j}+\sum_{j=i+1}^{n-1}a_jb_{n+i-j}$ and the **negative wrapped convolution** is $d_i=\sum_{j=0}^{i}a_jb_{i-j}-\sum_{j=i+1}^{n-1}a_jb_{n+i-j}$. The padded vector $[a_0,\dots,a_{n-1},0,\dots,0]^T$ of length $2n$ (Theorem 7.1) is also defined.
--
--   **Formalization Note** `entry a k` is the book's $a_k$ for an integer index $k$ (zero outside $0\le k<n$); all index arithmetic is in $\mathbb Z$, so no truncated subtraction occurs.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §7.1, pp. 254–256

import Mathlib

/-!
Convolution and wrapped convolutions — Aho, Hopcroft & Ullman, *The Design and Analysis of
Computer Algorithms* (1974), §7.1, p. 254 (convolution) and p. 256 (wrapped convolutions).

* The *convolution* of `a = [a₀, …, a_{n-1}]ᵀ` and `b = [b₀, …, b_{n-1}]ᵀ` is the length-`2n`
  vector `a ⊛ b = c = [c₀, …, c_{2n-1}]ᵀ` with `c_i = ∑_{j=0}^{n-1} a_j b_{i-j}`, where
  `a_k = b_k = 0` if `k < 0` or `k ≥ n` (p. 254).  In particular `c_{2n-1} = 0`.
* The *positive wrapped convolution* is the length-`n` vector `c` with
  `c_i = ∑_{j=0}^{i} a_j b_{i-j} + ∑_{j=i+1}^{n-1} a_j b_{n+i-j}`, and the *negative wrapped
  convolution* is `d` with `d_i = ∑_{j=0}^{i} a_j b_{i-j} − ∑_{j=i+1}^{n-1} a_j b_{n+i-j}`
  (p. 256).

Encodings: vectors of length `n` are functions `Fin n → R`; `entry a k` is the book's `a_k` for an
integer index `k`, with the convention `a_k = 0` outside `0 ≤ k < n`; `pad a` is the length-`2n`
vector `[a₀, …, a_{n-1}, 0, …, 0]ᵀ` of Theorem 7.1.  All index arithmetic is in `ℤ`, so no
truncated subtraction occurs.
-/

namespace AHU.FFT

variable {R : Type*} [CommRing R]

/-- The book's `a_k` for an integer index `k`, with `a_k = 0` if `k < 0` or `k ≥ n` (p. 254). -/
def entry {n : ℕ} (a : Fin n → R) (k : ℤ) : R :=
  if h : 0 ≤ k ∧ k < n then a ⟨k.toNat, by omega⟩ else 0

/-- The length-`2n` vector `[a₀, a₁, …, a_{n-1}, 0, …, 0]ᵀ` (Theorem 7.1, p. 255). -/
def pad {n : ℕ} (a : Fin n → R) : Fin (2 * n) → R :=
  fun i => entry a (i : ℕ)

/-- The convolution `a ⊛ b = [c₀, …, c_{2n-1}]ᵀ`, `c_i = ∑_{j=0}^{n-1} a_j b_{i-j}` with
out-of-range entries `0` (p. 254). -/
def convolution {n : ℕ} (a b : Fin n → R) : Fin (2 * n) → R :=
  fun i => ∑ j : Fin n, a j * entry b ((i : ℕ) - (j : ℕ) : ℤ)

/-- The positive wrapped convolution `c`,
`c_i = ∑_{j=0}^{i} a_j b_{i-j} + ∑_{j=i+1}^{n-1} a_j b_{n+i-j}` (p. 256). -/
def posWrappedConv {n : ℕ} (a b : Fin n → R) : Fin n → R :=
  fun i =>
    (∑ j ∈ Finset.range ((i : ℕ) + 1), entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ))) +
      ∑ j ∈ Finset.Ico ((i : ℕ) + 1) n,
        entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ))

/-- The negative wrapped convolution `d`,
`d_i = ∑_{j=0}^{i} a_j b_{i-j} − ∑_{j=i+1}^{n-1} a_j b_{n+i-j}` (p. 256). -/
def negWrappedConv {n : ℕ} (a b : Fin n → R) : Fin n → R :=
  fun i =>
    (∑ j ∈ Finset.range ((i : ℕ) + 1), entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ))) -
      ∑ j ∈ Finset.Ico ((i : ℕ) + 1) n,
        entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ))

end AHU.FFT


