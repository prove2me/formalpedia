-- Prove2me | Definitions.hex_02.hex_2a.Def_SubsetSumPartialMatch_SubsetSum_TapeBits
-- name    : SubsetSumPartialMatch_SubsetSum_TapeBits
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:57:39.682938+00:00
-- url     : https://prove2.me/theorems/022ad13f-40e3-4377-8561-6a9feede52af
-- title:
--   Tape blocks and decoding of hash parameters from random bits
-- statement:
--   Let $\omega=(\omega_0,\omega_1,\dots)\in\{0,1\}^{\mathbb N}$ be the random tape of the randomized RAM. For an offset $o$, a block length $u$ and an index $j$, the **$j$-th tape block** is the bit string
--   $$\omega_{o+ju},\ \omega_{o+ju+1},\ \dots,\ \omega_{o+ju+u-1}.$$
--
--   A bit string $b\in\{0,1\}^u$ encodes the number $\mathrm{val}(b)=\sum_{i<u}b_i2^i\in\{0,\dots,2^u-1\}$ (least significant bit first). A block $b$ of $2u$ bits encodes a pair of hash parameters: $\alpha=\mathrm{val}(b_0,\dots,b_{u-1})$ and $\beta=\mathrm{val}(b_u,\dots,b_{2u-1})$.
--
--   These definitions fix how an attempt of the subset sum algorithm draws its hash $h_{\alpha,\beta}$ from $H_p$ with $p=2^u$: each attempt reads its own block of $2u$ fresh coins.
--
--   **Formalization Note** `tapeBlock ω off u j` is the block as a function `Fin u → Bool`; `bitsToNat`, `decodeAlpha`, `decodeBeta` are the decodings.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, Section 2.2 (p. 11: h drawn uniformly from H_p, α, β independent uniform in Z_p; p. 14: n² independent attempts).

import Mathlib

namespace SubsetSumPartialMatch.SubsetSum

/-- The `j`-th block of `u` consecutive bits of the random tape `ω`, starting at position `off`:
bits `ω (off + j u), …, ω (off + j u + u - 1)`. -/
def tapeBlock (ω : ℕ → Bool) (off u j : ℕ) : Fin u → Bool := fun i => ω (off + j * u + i)

/-- The natural number with binary digits `b` (least significant bit first):
`∑_{i<u} b_i 2^i`, a number in `[0, 2^u)`. -/
def bitsToNat {u : ℕ} (b : Fin u → Bool) : ℕ := ∑ i : Fin u, (b i).toNat * 2 ^ (i : ℕ)

/-- The hash multiplier `α` read from a block of `2u` bits: the number written by its first `u`
bits. -/
def decodeAlpha {u : ℕ} (b : Fin (2 * u) → Bool) : ℕ :=
  bitsToNat fun i : Fin u => b ⟨i, by omega⟩

/-- The hash offset `β` read from a block of `2u` bits: the number written by its last `u` bits. -/
def decodeBeta {u : ℕ} (b : Fin (2 * u) → Bool) : ℕ :=
  bitsToNat fun i : Fin u => b ⟨u + i, by omega⟩

end SubsetSumPartialMatch.SubsetSum


