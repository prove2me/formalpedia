-- Prove2me | Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
-- name    : InfoCausalityTLM_Box
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:32.714292+00:00
-- url     : https://prove2.me/theorems/695c8557-693b-5c61-89c0-d255c37aa0f7
-- title:
--   Binary non-signaling boxes, correlators, re-normalized correlators $D_{x,y}$ (Eq. (4)) and the TLM criterion (Eq. (3))
-- statement:
--   In the simplest Bell scenario Alice and Bob have inputs $x,y\in\{0,1\}$ and outputs $a,b\in\{0,1\}$. A **non-signaling box** is a behaviour $P(a,b\mid x,y)\ge0$ with $\sum_{a,b}P(a,b\mid x,y)=1$, Alice's marginal $P(a\mid x)=\sum_bP(a,b\mid x,y)$ independent of $y$ and Bob's marginal $P(b\mid y)=\sum_aP(a,b\mid x,y)$ independent of $x$. Its correlators are
--
--   $$
--   \langle a_xb_y\rangle=\sum_{a,b}(-1)^{a\oplus b}P(a,b\mid x,y),\quad
--   \langle a_x\rangle=\sum_a(-1)^aP(a\mid x),\quad
--   \langle b_y\rangle=\sum_b(-1)^bP(b\mid y),
--   $$
--
--   and the **re-normalized correlators** are (Eq. (4))
--
--   $$
--   D_{x,y}=\frac{\langle a_xb_y\rangle-\langle a_x\rangle\langle b_y\rangle}{\sqrt{(1-\langle a_x\rangle^2)(1-\langle b_y\rangle^2)}},
--   $$
--
--   defined when the marginals are **non-deterministic**, $|\langle a_x\rangle|<1$ and $|\langle b_y\rangle|<1$. The **Tsirelson–Landau–Masanes (TLM) criterion** is
--
--   $$
--   \Big|\sum_{x,y}\arcsin D_{x,y}-2\arcsin D_{x',y'}\Big|\le\pi\qquad\text{for every }(x',y')\in\{0,1\}^2;
--   $$
--
--   the pattern $(x',y')=(1,1)$ is Eq. (3), $|\arcsin D_{0,0}+\arcsin D_{0,1}+\arcsin D_{1,0}-\arcsin D_{1,1}|\le\pi$.
--
--   **Formalization Note** Bits are `Fin 2` and $a\oplus b$ is addition in `Fin 2`. $P(a\mid x)$ is evaluated at $y=0$ and $P(b\mid y)$ at $x=0$ (no-signaling makes the choice immaterial for a box). Outside the non-deterministic domain Lean's $D_{x,y}$ is a junk value; every statement assumes `NondetMarginals`.
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eqs. (3)–(4), p. 2; Eqs. (A4)–(A5), p. 5

import Mathlib

/-!
# Binary non-signaling boxes, correlators, re-normalized correlators `D_{x,y}`, TLM criterion

Gachechiladze and Miklin, arXiv:2609.10508v1, p. 2 (Fig. 1 caption, Eqs. (3)–(4)) and p. 5
(Eqs. (A4)–(A5)). All inputs `x, y` and outputs `a, b` are bits, encoded as `Fin 2`; `a + b` in
`Fin 2` is the sum modulo 2, `a ⊕ b`.
-/

namespace InfoCausalityTLM

/-- A behaviour of the simplest Bell scenario: `P a b x y = P(a, b | x, y)`. -/
abbrev Behaviour : Type := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ

/-- The sign `(−1)^a` of a bit. -/
def sgn (a : Fin 2) : ℝ := (-1) ^ (a : ℕ)

/-- A binary-input/binary-output **non-signaling box**: `P(a,b|x,y) ≥ 0`,
`∑_{a,b} P(a,b|x,y) = 1` for every `x, y`, Alice's marginal `∑_b P(a,b|x,y)` does not depend on
`y`, and Bob's marginal `∑_a P(a,b|x,y)` does not depend on `x`. -/
structure IsNSBox (P : Behaviour) : Prop where
  nonneg : ∀ a b x y, 0 ≤ P a b x y
  normalized : ∀ x y, ∑ a, ∑ b, P a b x y = 1
  noSignalingA : ∀ a x, ∑ b, P a b x 0 = ∑ b, P a b x 1
  noSignalingB : ∀ b y, ∑ a, P a b 0 y = ∑ a, P a b 1 y

/-- Alice's marginal `P(a|x) = ∑_b P(a,b|x,y)` (evaluated at `y = 0`; independent of `y` for a
non-signaling box). -/
def margA (P : Behaviour) (a x : Fin 2) : ℝ := ∑ b, P a b x 0

/-- Bob's marginal `P(b|y) = ∑_a P(a,b|x,y)` (evaluated at `x = 0`; independent of `x` for a
non-signaling box). -/
def margB (P : Behaviour) (b y : Fin 2) : ℝ := ∑ a, P a b 0 y

/-- Two-body correlator `⟨a_x b_y⟩ = ∑_{a,b} (−1)^{a⊕b} P(a,b|x,y)`. -/
def corrAB (P : Behaviour) (x y : Fin 2) : ℝ := ∑ a, ∑ b, sgn (a + b) * P a b x y

/-- Alice's one-body correlator `⟨a_x⟩ = ∑_a (−1)^a P(a|x)`. -/
def corrA (P : Behaviour) (x : Fin 2) : ℝ := ∑ a, sgn a * margA P a x

/-- Bob's one-body correlator `⟨b_y⟩ = ∑_b (−1)^b P(b|y)`. -/
def corrB (P : Behaviour) (y : Fin 2) : ℝ := ∑ b, sgn b * margB P b y

/-- Re-normalized two-body correlator, Eq. (4):
`D_{x,y} = (⟨a_x b_y⟩ − ⟨a_x⟩⟨b_y⟩) / √((1 − ⟨a_x⟩²)(1 − ⟨b_y⟩²))`.
Meaningful when `|⟨a_x⟩| < 1` and `|⟨b_y⟩| < 1` (`NondetMarginals`). -/
noncomputable def D (P : Behaviour) (x y : Fin 2) : ℝ :=
  (corrAB P x y - corrA P x * corrB P y) /
    Real.sqrt ((1 - corrA P x ^ 2) * (1 - corrB P y ^ 2))

/-- Non-deterministic local marginals: `|⟨a_x⟩| < 1` and `|⟨b_y⟩| < 1` for all `x, y` (the domain
on which Eq. (4) is defined; the paper's "for nonzero local marginals", p. 3). -/
def NondetMarginals (P : Behaviour) : Prop :=
  (∀ x, |corrA P x| < 1) ∧ ∀ y, |corrB P y| < 1

/-- The **Tsirelson–Landau–Masanes criterion** in all four sign patterns: for every
`(x', y') ∈ {0,1}²`,
`|∑_{x,y} arcsin D_{x,y} − 2 arcsin D_{x',y'}| ≤ π`.
The pattern `(x', y') = (1, 1)` is Eq. (3) as printed,
`|asin D_{0,0} + asin D_{0,1} + asin D_{1,0} − asin D_{1,1}| ≤ π`. -/
def TLMCriterion (P : Behaviour) : Prop :=
  ∀ x' y' : Fin 2,
    |(∑ x, ∑ y, Real.arcsin (D P x y)) - 2 * Real.arcsin (D P x' y')| ≤ Real.pi

end InfoCausalityTLM


