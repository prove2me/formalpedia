-- Prove2me | Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol
-- name    : InfoCausalityTLM_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:22.388579+00:00
-- url     : https://prove2.me/theorems/aee0ef63-b0f8-57c3-9dea-8f8f171c2946
-- title:
--   The parity protocol family, generalized information causality (Eq. (2)), the channels (A6) and the van Dam channel
-- statement:
--   Alice receives bits $x_0,x_1$ with law (5), $P(x_0,x_1)=\tfrac14\big(1+(-1)^{x_0\oplus x_1}\varepsilon\big)$, $\varepsilon\in[-1,1]$; Bob receives $y\in\{0,1\}$ independently. Alice inputs $x=x_0\oplus x_1$ into the box, obtains $a$, and sends her record $m=(x_0,x_1,a)$ through a classical channel $W(m'\mid x_0,x_1,a)$ with binary output $m'$; Bob inputs $y$, obtains $b$ and keeps the transcript $(m',b)$. Given $y$ the joint law is
--
--   $$
--   \Pr(x_0,x_1,a,b,m'\mid y)=P(x_0,x_1)\,P(a,b\mid x_0\oplus x_1,y)\,W(m'\mid x_0,x_1,a).
--   $$
--
--   A box satisfies **generalized information causality for the parity protocol family** if for every $\varepsilon\in[-1,1]$ and every such channel $W$,
--
--   $$
--   I(x_0;m',b\mid y=0)+I(x_1;m',b\mid y=1,x_0)\le I(m;m'),\qquad(2)
--   $$
--
--   with the left terms computed from the $y=0$ and $y=1$ laws and $I(m;m')$ from the law $P(x_0,x_1)P(a\mid x_0\oplus x_1)W(m'\mid m)$. The channels (A6) are $W(m'\mid m)=\tfrac12+(-1)^{m'}\tfrac{e_c}{2}f_m$ (a channel when $|e_cf_m|\le1$), and the **van Dam channel** is the perfect binary channel $m'=a\oplus x_0$.
--
--   **Formalization Note** Information quantities are in bits (`InfoCausalityTLM.mutualInfo`, `condMutualInfo`); inequality (2) does not depend on the base. `ParityGIC` quantifies over every binary-output channel on the record $(x_0,x_1,a)$ and every $\varepsilon\in[-1,1]$, the family used in the proofs of Theorems 1 and 2.
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eq. (2), p. 2; Eqs. (5)–(6), pp. 2–3; Eq. (A6), p. 5; van Dam protocol, pp. 3–4

import Mathlib
import Definitions.hex_dd.hex_3d.Def_InfoCausalityTLM_Information
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box

/-!
# The parity protocol family and generalized information causality (Eq. (2))

Gachechiladze and Miklin, arXiv:2609.10508v1, Eq. (2), p. 2; Eqs. (5)–(6), pp. 2–3; Eq. (A6),
p. 5; van Dam protocol, pp. 3–4.

Alice receives bits `x0, x1` with law (5), `P(x0,x1) = (1 + (−1)^{x0⊕x1} ε)/4`, `ε ∈ [−1,1]`;
Bob receives `y`, independent of `x0, x1`. Alice measures `x = x0 ⊕ x1` on the box, obtains `a`,
and sends her record `m = (x0, x1, a)` through a classical channel with binary output `m'`.
Bob measures `y`, obtains `b`, and keeps the transcript `(m', b)`.
-/

namespace InfoCausalityTLM

/-- Alice's input law, Eq. (5): `P(x0, x1) = (1 + (−1)^{x0⊕x1} ε)/4`. -/
noncomputable def inputLaw (ε : ℝ) (x0 x1 : Fin 2) : ℝ := (1 + sgn (x0 + x1) * ε) / 4

/-- A classical channel from Alice's record `(x0, x1, a)` to a bit `m'`:
`W x0 x1 a m' = P(m' | x0, x1, a)`. -/
abbrev Channel : Type := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ

/-- `W` is a channel: transition probabilities are non-negative and sum to one for every input. -/
def IsBinaryChannel (W : Channel) : Prop :=
  (∀ x0 x1 a m', 0 ≤ W x0 x1 a m') ∧ ∀ x0 x1 a, ∑ m', W x0 x1 a m' = 1

/-- Joint law of the protocol given Bob's input `y`:
`Pr(x0, x1, a, b, m' | y) = P(x0, x1) · P(a, b | x0 ⊕ x1, y) · W(m' | x0, x1, a)`. -/
noncomputable def protocolLaw (P : Behaviour) (ε : ℝ) (W : Channel) (y x0 x1 a b m' : Fin 2) : ℝ :=
  inputLaw ε x0 x1 * P a b (x0 + x1) y * W x0 x1 a m'

/-- Left-hand side of Eq. (2): `I(x0; m', b | y = 0) + I(x1; m', b | y = 1, x0)`, the first
term the mutual information of `x0` and the transcript `(m', b)` under the `y = 0` law, the second
the conditional mutual information of `x1` and `(m', b)` given `x0` under the `y = 1` law. -/
noncomputable def gicLHS (P : Behaviour) (ε : ℝ) (W : Channel) : ℝ :=
  mutualInfo (fun (x0 : Fin 2) (mb : Fin 2 × Fin 2) =>
      ∑ x1, ∑ a, protocolLaw P ε W 0 x0 x1 a mb.2 mb.1)
    + condMutualInfo (fun (x1 : Fin 2) (mb : Fin 2 × Fin 2) (x0 : Fin 2) =>
      ∑ a, protocolLaw P ε W 1 x0 x1 a mb.2 mb.1)

/-- Right-hand side of Eq. (2): `I(m; m')` for the record `m = (x0, x1, a)` with law
`P(x0, x1) P(a | x0 ⊕ x1)` and the channel output `m'`. -/
noncomputable def gicRHS (P : Behaviour) (ε : ℝ) (W : Channel) : ℝ :=
  mutualInfo (fun (m : Fin 2 × Fin 2 × Fin 2) (m' : Fin 2) =>
    inputLaw ε m.1 m.2.1 * margA P m.2.2 (m.1 + m.2.1) * W m.1 m.2.1 m.2.2 m')

/-- **Generalized information causality for the parity protocol family**, Eq. (2): for every
input correlation `ε ∈ [−1, 1]` (Eq. (5)) and every classical channel `W` from Alice's record
`(x0, x1, a)` to a bit `m'`,
`I(x0; m', b | y = 0) + I(x1; m', b | y = 1, x0) ≤ I(m; m')`. -/
def ParityGIC (P : Behaviour) : Prop :=
  ∀ ε : ℝ, -1 ≤ ε → ε ≤ 1 → ∀ W : Channel, IsBinaryChannel W → gicLHS P ε W ≤ gicRHS P ε W

/-- The channel family (A6): `P(m' | m) = 1/2 + (−1)^{m'} (e_c/2) f_m`; a channel when
`|e_c f_m| ≤ 1` for every `m`. -/
noncomputable def channelA6 (e : ℝ) (f : Fin 2 → Fin 2 → Fin 2 → ℝ) : Channel :=
  fun x0 x1 a m' => 1 / 2 + sgn m' * (e / 2) * f x0 x1 a

/-- The van Dam channel: the perfect binary channel carrying `m = a ⊕ x0`,
`P(m' | x0, x1, a) = [m' = a ⊕ x0]`. -/
def vanDamChannel : Channel :=
  fun x0 _x1 a m' => if m' = a + x0 then 1 else 0

end InfoCausalityTLM


