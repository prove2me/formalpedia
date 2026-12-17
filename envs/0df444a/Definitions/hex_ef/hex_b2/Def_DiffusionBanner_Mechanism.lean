-- Prove2me | Definitions.hex_ef.hex_b2.Def_DiffusionBanner_Mechanism
-- name    : DiffusionBanner_Mechanism
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:57.718071+00:00
-- url     : https://prove2.me/theorems/efb2e433-ced2-5242-b08e-e70e7188f6a7
-- title:
--   Single-parameter mechanisms, the Myerson payment rule (7) and dominant-strategy truthfulness
-- statement:
--   Bidders are $\mathrm{Fin}\,n$; a bid profile is $b\in\mathbb R^n$, and $(z,b_{-i})$ is $b$ with its $i$-th coordinate replaced by $z$. An allocation rule is $x:\mathbb R^n\to\mathbb R^n$ ($x_i(b_i,b_{-i})$, bidder $i$'s allocation) and a payment rule is $p:\mathbb R^n\to\mathbb R^n$.
--
--   1. **Myerson payment rule** (Eq. (7), p. 11): $p_i(b_i,b_{-i}) = b_i\,x_i(b_i,b_{-i}) - \int_0^{b_i} x_i(z,b_{-i})\,dz$.
--   2. **Utility** (p. 11): a bidder $i$ of type $m$ facing the profile $b$ obtains $u_i = m\,x_i(b) - p_i(b)$ (quasi-linear).
--   3. **Truthful at $(i,b_{-i})$** (p. 11): for every type $m\ge0$ and every alternative bid $b'\ge0$, $m\,x_i(b',b_{-i})-p_i(b',b_{-i}) \le m\,x_i(m,b_{-i})-p_i(m,b_{-i})$ — no alternative bid yields a strictly higher utility than bidding the type.
--   4. **Truthful mechanism**: truthful at $(i,b_{-i})$ for every bidder $i$ and every profile $b_{-i}\in\mathbb R_{\ge0}^{n-1}$.
--
--   **Formalization Note** The allocation is real-valued (Myerson's lemma needs no range condition; in this paper $x_i$ is an expected alignment in $[0,1]$). The integral is the interval integral; for an allocation monotone in the own bid it is a Riemann integral, so no integrability condition is attached.
-- source:
--   Sun, Huang, Zhu, Daras and Daskalakis, Diffusion Based Auctions for Multi-Winner Banner Ads, arXiv:2610.14473v1, Section 3.2 and Section 3.5.1, Eq. (7), pp. 9, 11

import Mathlib

namespace DiffusionBanner

/-!
# Single-parameter mechanisms, the Myerson payment rule (7) and dominant-strategy truthfulness

Sun, Huang, Zhu, Daras and Daskalakis, *Diffusion Based Auctions for Multi-Winner Banner Ads*,
arXiv:2610.14473v1, Section 3.2 (p. 9) and Section 3.5.1, Eq. (7) (p. 11).

**Formalization Note.**
* Bidders are `Fin n`. A bid profile is `b : Fin n → ℝ`; the paper's bids lie in `ℝ≥0` (p. 9), and
  every statement of the mission quantifies over nonnegative own bids and types explicitly.
* An allocation rule is `x : (Fin n → ℝ) → Fin n → ℝ`, `x b i` being bidder `i`'s (expected)
  allocation `x_i(b_i, b_{-i})`. It is real-valued: Myerson's lemma as recalled on p. 11 needs no
  range condition. In this paper `x_i` is an expected alignment with values in `[0,1]`
  (`DiffusionBanner.expectedAlignment`).
* A payment rule is `p : (Fin n → ℝ) → Fin n → ℝ`, `p b i` being `p_i(b_i, b_{-i})`.
* `(b_i, b_{-i})` with own bid `z` is `Function.update b i z`; the `i`-th coordinate of `b` is
  ignored there, so `b` stands for `b_{-i}`.
* The integral in (7) is the interval integral `∫ z in 0..b_i`. For an allocation monotone in the
  own bid on `[0, ∞)` it is a genuine Riemann integral (monotone functions are interval
  integrable), so no integrability condition is attached.
-/

open Function

/-- The Myerson payment rule, Eq. (7) (p. 11):
`p_i(b_i, b_{-i}) = b_i · x_i(b_i, b_{-i}) − ∫_0^{b_i} x_i(z, b_{-i}) dz`. -/
noncomputable def myersonPayment {n : ℕ} (x : (Fin n → ℝ) → Fin n → ℝ) (b : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  b i * x b i - ∫ z in (0 : ℝ)..b i, x (update b i z) i

/-- Quasi-linear utility (p. 11): a bidder `i` of type `m` facing the bid profile `b` obtains
`u_i = m · x_i(b) − p_i(b)`. -/
def utility {n : ℕ} (x p : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) (m : ℝ) (b : Fin n → ℝ) : ℝ :=
  m * x b i - p b i

/-- Truthful bidding is a dominant strategy for bidder `i` against the others' bids `b_{-i}`
(the coordinates of `b` other than `i`), p. 11: for every type `m ≥ 0` and every alternative bid
`b' ≥ 0`, bidding `m` gives at least the utility of bidding `b'`
("no alternative bid would yield them a strictly higher utility"). -/
def IsTruthfulAt {n : ℕ} (x p : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) (b : Fin n → ℝ) : Prop :=
  ∀ m : ℝ, 0 ≤ m → ∀ b' : ℝ, 0 ≤ b' →
    utility x p i m (update b i b') ≤ utility x p i m (update b i m)

/-- The mechanism `(x, p)` is truthful (truthful bidding is a dominant strategy) when
`IsTruthfulAt` holds for every bidder and every profile of others' bids in `ℝ≥0`. -/
def IsTruthful {n : ℕ} (x p : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (b : Fin n → ℝ), (∀ j, 0 ≤ b j) → IsTruthfulAt x p i b

end DiffusionBanner


