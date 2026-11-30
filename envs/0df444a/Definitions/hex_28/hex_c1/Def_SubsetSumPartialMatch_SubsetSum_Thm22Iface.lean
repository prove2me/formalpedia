-- Prove2me | Definitions.hex_28.hex_c1.Def_SubsetSumPartialMatch_SubsetSum_Thm22Iface
-- name    : SubsetSumPartialMatch_SubsetSum_Thm22Iface
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:53:59.858807+00:00
-- url     : https://prove2.me/theorems/28c13ecd-2f5f-410f-bc55-e1b668e5b9bd
-- title:
--   Interfaces of the algorithm of Theorem 2.2: padding, hash bits, many sums, phase words
-- statement:
--   Bookkeeping objects for the algorithm of Theorem 2.2.
--
--   1. **Padding.** For an instance $z\in\mathbb Z^n$ put $n'=6\lceil n/6\rceil$ and let $z'\in\mathbb Z^{n'}$ be $z$ followed by $n'-n\le5$ zeros. Solutions of $(z,\tau)$ and $(z',\tau)$ correspond by restriction and extension.
--   2. **Hash bits.** $u$ is the exponent of the hash modulus of the padded instance, so that
--   $$p=2^u=\text{the least power of two exceeding }2N_{\mathrm{sum}}\Bigl(|\tau|+\sum_i|z'_i|+1\Bigr),$$
--   where $N_{\mathrm{sum}}$ counts the distinct subset sums of the first $n'/3$ entries of $z'$.
--   3. **Many sums.** The instance is in the many-distinct-sums case if
--   $$N_{\mathrm{sum}}>2^{(1-2\xi/3)n'/3}.$$
--   4. **Machine words.** The continuation output of the deterministic first phase is the word list $(2,u,n'/6+1,n'^2)$: a marker, the number of hash bits, the number of support layers and the number of attempts per layer. The input of one attempt is the instance followed by a layer index $w$ and the hash parameters $\alpha,\beta$.
--
--   These objects connect the deterministic phases of the algorithm with its randomized driver, which draws $2u$ fresh random bits per attempt.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Theorem 2.2, pp. 10–15 (padding to 6 | n on p. 10; the few/many distinct sums dichotomy with threshold 2^{(1-2ξ/3)n/3} on p. 11; the hash modulus p on p. 13; n^2 attempts per layer on p. 14).

import Mathlib
import Definitions.hex_10.hex_33.Def_SubsetSumPartialMatch_SubsetSum_Problem
import Definitions.hex_73.hex_93.Def_SubsetSumPartialMatch_SubsetSum_Reduction

namespace SubsetSumPartialMatch.SubsetSum

/-- The padded length `n' = 6 ⌈n / 6⌉`: the least multiple of `6` that is at least `n`. -/
def padLen (n : ℕ) : ℕ := 6 * ((n + 5) / 6)

/-- The instance `z` padded with at most five zeros to length `padLen n`. -/
def padZ {n : ℕ} (z : Fin n → ℤ) : Fin (padLen n) → ℤ :=
  fun i => if h : i.val < n then z ⟨i.val, h⟩ else 0

/-- The exponent `u` of the hash modulus of the padded instance: `hashModulus (padZ z) τ = 2^u`. -/
def hashBits {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) : ℕ :=
  Nat.log 2 (2 * Nsum (padZ z) * (τ.natAbs + ∑ i, (padZ z i).natAbs + 1)) + 1

/-- The many-distinct-sums case of the proof of Theorem 2.2 (p. 11): the padded prefix has
`N_sum > 2^{(1 - 2ξ/3) n' / 3}` distinct subset sums. -/
def ManySums (ξ : ℝ) {n : ℕ} (z : Fin n → ℤ) : Prop :=
  (2 : ℝ) ^ ((1 - 2 * ξ / 3) * (padLen n : ℝ) / 3) < (Nsum (padZ z) : ℝ)

/-- The "continue" output of the deterministic preprocessing: the marker `2`, the number `u` of
hash bits, the number `n'/6 + 1` of support layers and the number `n'^2` of attempts per layer. -/
def contWords {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) : List ℤ :=
  [2, (hashBits z τ : ℤ), ((padLen n / 6 + 1 : ℕ) : ℤ), ((padLen n ^ 2 : ℕ) : ℤ)]

/-- The input of one attempt: the instance, then the layer index `w` and the hash `(α, β)`. -/
def attWords {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) : List ℤ :=
  instanceWords z τ ++ [(w : ℤ), (α : ℤ), (β : ℤ)]

end SubsetSumPartialMatch.SubsetSum


