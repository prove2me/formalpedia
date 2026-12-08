-- Prove2me | Definitions.hex_cb.hex_a5.Def_MayersUSQC_Privacy
-- name    : MayersUSQC_Privacy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:18.389879+00:00
-- url     : https://prove2.me/theorems/cba52dad-1d25-51bf-a136-28bc06ca7b4f
-- title:
--   The privacy criterion ($f$-privacy, Definition 1) and $\sigma$-informative views (Definition 3)
-- statement:
--   Eve's view $v$ and Alice's key $k\in\{0,1\}^{m(v)}$ have a joint law $p(k,v)$; the key length $m(v)$ is part of the view (Section 2.4). With $p(v)=\sum_kp(k,v)$, $p(k|v)=p(k,v)/p(v)$ and $p(m)=\Pr(m(v)=m)$:
--
--   * $H_m(k|v)=-\sum_v\sum_{k\in\{0,1\}^m}p(k,v|m)\log_2p(k|v)$, where $p(k,v|m)=p(k,v)/p(m)$ if $m(v)=m$ and $0$ otherwise;
--   * the privacy sum is $\sum_mp(m)\,(m-H_m(k|v))$ (Eq. (1)); a protocol is **$f$-private** if this sum is at most $f$ for every strategy of Eve (Definition 1);
--   * for $\sigma\ge0$ the view $v$ is **$\sigma$-informative** about $k$ if $|p(k|v)-2^{-m}|\le2^{-m}\sigma$, $m=m(v)$; $\mathcal N_\sigma$ is the event that this holds (Definition 3);
--   * $\Pr(\mathcal A)=\sum_{(k,v)\in\mathcal A}p(k,v)$ for an event $\mathcal A$ of the pair.
--
--   **Formalization Note** Binary strings of length $n$ are `Fin n → ZMod 2`; pairs $(v,k)$ form the dependent sum `Σ v, Bits (m v)`. A law is a nonnegative, finitely supported function summing to $1$ (`IsKeyViewLaw`); all sums are `tsum`s, finite on such a law. Terms with $p(k,v)=0$ contribute $0$ (with Lean's $0/0=0$, $\log_20=0$).
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Section 2.4 and Definitions 1, 3, pp. 354–356

import Mathlib

/-!
# Privacy criterion and σ-informative views (Definitions 1 and 3)

Mayers, *Unconditional Security in Quantum Cryptography*, arXiv:quant-ph/9802025 (J. ACM 48(3)
text), Section 2.4 and Definitions 1, 3, pp. 354–356.

The joint law of Eve's view `v` and Alice's key `k` is a nonnegative function `p` on the pairs
`(v, k)` whose key `k ∈ {0,1}^{m(v)}` has the length `m(v)` recorded in the view (Section 2.4:
"The length of the key is always defined and included in Eve's view"). A pair is an element of
the dependent sum `KeyView V m = Σ v : V, Bits (m v)`.

* `probView p v = p(v) = Σ_k p(k, v)`; `condKey p (v, k) = p(k | v) = p(k, v) / p(v)`.
* `probLen p l = p(m) = Pr(m(v) = l)`.
* `condEntropyLen p l = H_m(k|v) = −Σ_v Σ_{k ∈ {0,1}^m} p(k, v | m) log₂ p(k | v)` with
  `p(k, v | m) = p(k, v)/p(m)` when `m(v) = m` and `0` otherwise (p. 355).
* `privacySum p = Σ_m p(m)(m − H_m(k|v))`, the left-hand side of (1).

Sums over pairs are `tsum`s; for a law with finite support (every law of the protocol) they are
finite sums. A summand with `p(k, v) = 0` contributes `0`.
-/

namespace MayersUSQC

/-- Binary strings of length `n`, `{0,1}^n`, as vectors over `GF(2) = ZMod 2`. -/
abbrev Bits (n : ℕ) : Type := Fin n → ZMod 2

/-- Pairs `(v, k)` of a view `v` and a key `k ∈ {0,1}^{m(v)}`. -/
abbrev KeyView (V : Type*) (m : V → ℕ) : Type _ := Σ v : V, Bits (m v)

variable {V : Type*} {m : V → ℕ}

/-- `p(v) = Σ_{k ∈ {0,1}^{m(v)}} p(k, v)`. -/
noncomputable def probView (p : KeyView V m → ℝ) (v : V) : ℝ :=
  ∑ k : Bits (m v), p ⟨v, k⟩

/-- `p(k | v) = p(k, v) / p(v)`. -/
noncomputable def condKey (p : KeyView V m → ℝ) (x : KeyView V m) : ℝ :=
  p x / probView p x.1

/-- `p(m) = Pr(m(v) = l)`. -/
noncomputable def probLen (p : KeyView V m → ℝ) (l : ℕ) : ℝ :=
  ∑' x : KeyView V m, if m x.1 = l then p x else 0

/-- Definition 1 (p. 355): `H_m(k|v) = −Σ_v Σ_{k ∈ {0,1}^m} p(k, v | m) log₂ p(k | v)`, where
`p(k, v | m) = p(k, v) / p(m)` if `m(v) = m` and `0` otherwise. -/
noncomputable def condEntropyLen (p : KeyView V m → ℝ) (l : ℕ) : ℝ :=
  -∑' x : KeyView V m,
    if m x.1 = l then (p x / probLen p l) * Real.logb 2 (condKey p x) else 0

/-- Definition 1, Eq. (1) (pp. 354–355): `Σ_m p(m)(m − H_m(k|v))`. -/
noncomputable def privacySum (p : KeyView V m → ℝ) : ℝ :=
  ∑' l : ℕ, probLen p l * ((l : ℝ) - condEntropyLen p l)

/-- `p` is a probability law on the pairs `(v, k)` with finite support. -/
def IsKeyViewLaw (p : KeyView V m → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (Function.support p).Finite ∧ ∑' x, p x = 1

/-- Definition 1 (p. 354): a protocol, given as the law `law s` of `(v, k)` for each strategy `s`
of Eve, is `f`-private if `Σ_m p(m)(m − H_m(k|v)) ≤ f` for every strategy. -/
def IsFPrivate {S : Type*} (law : S → KeyView V m → ℝ) (f : ℝ) : Prop :=
  ∀ s, privacySum (law s) ≤ f

/-- `Pr(A) = Σ_{(v,k) ∈ A} p(k, v)` for an event `A` of the pair `(v, k)`. -/
noncomputable def probEvent (p : KeyView V m → ℝ) (A : KeyView V m → Prop) : ℝ := by
  classical exact ∑' x, if A x then p x else 0

/-- Definition 3 (p. 356): the view `v` is `σ`-informative about `k` if
`|p(k|v) − 1/2^m| ≤ 2^{−m} σ`, `m = m(v)`. As a predicate on pairs `(v, k)` it is the event
`𝒩_σ`. -/
def IsInformative (p : KeyView V m → ℝ) (σ : ℝ) (x : KeyView V m) : Prop :=
  |condKey p x - ((2 : ℝ) ^ m x.1)⁻¹| ≤ ((2 : ℝ) ^ m x.1)⁻¹ * σ

end MayersUSQC


