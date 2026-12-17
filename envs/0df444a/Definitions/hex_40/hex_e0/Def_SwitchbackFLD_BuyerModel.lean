-- Prove2me | Definitions.hex_40.hex_e0.Def_SwitchbackFLD_BuyerModel
-- name    : SwitchbackFLD_BuyerModel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:43:09.889796+00:00
-- url     : https://prove2.me/theorems/40e0b27a-9ef3-59d7-a2c3-71e536e1c392
-- title:
--   Forward-looking buyers: public histories, beliefs, optimal value and the buy-when-indifferent decision
-- statement:
--   A **public history** through period $t$ is $h_t=((p_1,e_1),\dots,(p_t,e_t))$ with prices $p_\tau\ge0$ and $e_\tau$ the indicator that the experiment has ended. A **switchback design** $(S,q,\delta)$ has prices $p(0),\dots,p(K)$ with probabilities $q_i$ and ending probability $\delta$.
--
--   1. **Beliefs (Assumption 5, p. 14).** At an ongoing history ($e_1=\dots=e_t=0$) the buyer believes the experiment continues with probability $1-\delta$, the next price then being $p(i)$ with probability $q_i$, and ends with probability $\delta$, the next price then following an arbitrary post-experiment belief. That belief is a family of Markov kernels $\kappa_n$ (the conditional law of the next public entry given a history of length $n$), which is also the whole belief once the experiment has ended. Prices are nonnegative under every belief.
--   2. **Continuation value** of a value function $J$: $W_J(h_t)=\gamma\,\mathbb E[J(h_{t+1})\mid h_t]$ under that belief.
--   3. **Optimal value (p. 11):** the bounded measurable solution $J$ of the Bellman equation $J(h_t)=\max\{v-p_t,\ \gamma\,\mathbb E[J(h_{t+1})\mid h_t]\}$ at every nonempty history. For $\gamma<1$ the Bellman operator is a $\gamma$-contraction, so the solution exists and is unique.
--   4. **Optimal decision with the tie rule (p. 11):** at $h_t$ the buyer buys iff $v-p_t\ge W_J(h_t)$ ("buy when indifferent").
--   5. **Option value of waiting (p. 15):** $B(p)=\frac{\gamma}{1-\gamma}Q(p)E(p)=\frac{\gamma}{1-\gamma}\mathbb E[(p-P)^+]$ for $P$ a random experimental price.
--
--   **Formalization Note** The paper's belief $\phi(\omega)$ is a law on infinite sequences of public entries together with fixed conditional transition kernels, including at histories of probability zero (p. 10). It is encoded by those kernels. Assumption 5 fixes them at ongoing histories, and the rest is the arbitrary `PostBelief`. Prices live in $[0,\infty)$ (`ℝ≥0`).
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, pp. 10–11, 13–15 (equilibrium behaviour, switchback design, Assumption 5, option value)

import Mathlib

namespace SwitchbackFLD

/-!
# Forward-looking buyers: public histories, beliefs, optimal value and the optimal decision

Wu, Johari, Syrgkanis and Weintraub, *Switchback Price Experiments with Forward-Looking Demand*,
arXiv:2410.14904v2, §3 "Equilibrium Behavior" (pp. 10–11), §3.2 (switchback design, p. 13),
Assumption 5 (p. 14) and the option value of waiting (p. 15).

**Formalization Note.**
* A public history through period `n` is `h = ((p_1,e_1),…,(p_n,e_n))`, a map `Fin n → Entry`
  with `Entry = ℝ≥0 × Bool` (price, experiment-ended indicator). Prices are nonnegative
  "including under every buyer's beliefs about post-experiment prices" (p. 10), so the price
  coordinate is `ℝ≥0`.
* The paper fixes measurable conditional transition kernels of the belief `ϕ(ω)` on public
  histories, including at histories of probability zero (p. 10). Under Assumption 5 (p. 14) the
  kernel at an ongoing history (every `e_τ = false`) is the design law: with probability `1 − δ`
  the experiment continues and the next price is `p(i)` with probability `q_i`; with probability
  `δ` it ends and the next price follows the buyer's (arbitrary) post-experiment belief. The
  arbitrary part is a `PostBelief`: a Markov kernel `κ n` from histories of length `n` to the next
  entry. At an ongoing history only its price marginal is used (the law of the first
  post-experiment price); at a history where the experiment has ended it is the whole belief.
  Assumption 5 is thereby built into `contValue`: every belief consistent with the design and
  arbitrary after the experiment is of this form, and conversely.
* The optimal value is the fixed point of the Bellman equation of p. 11,
  `J(h_t) = max{v − p_t, γ E[J(h_{t+1}) | h_t]}`, among bounded measurable functions. For
  `γ < 1` the Bellman operator is a `γ`-contraction in the sup norm on bounded measurable
  functions (p. 11), so the fixed point exists and is unique; `IsOptimalValue` is that fixed
  point. `J 0` (the empty history) carries no equation: a buyer arrives at some `t ≥ 1`.
* The optimal strategy with the paper's tie convention ("buys when indifferent", p. 11) buys at
  `h_t` iff `v − p_t ≥ W*(h_t)`, the optimal continuation value after waiting. `Buys` states this
  with the optimal value `J`; since `J` is unique, `∃ J` is the same as `∀ J`.
* `optionValue S q γ p = γ/(1−γ) · E[(p − P)^+]` with `P ∼ q` on `S`; this is the paper's
  `B(p) = γ/(1−γ) Q(p) E(p)` because `Q(p)E(p) = E[(p − P)^+]` (p. 15), written without the
  conditional expectation `E(p)` so that `Q(p) = 0` needs no convention.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- An entry of the public history: the posted price and whether the experiment has ended. -/
abbrev Entry : Type := ℝ≥0 × Bool

/-- A public history through period `n`: `((p_1,e_1),…,(p_n,e_n))`. -/
abbrev Hist (n : ℕ) : Type := Fin n → Entry

/-- A buyer's belief about post-experiment prices: a Markov kernel for the next public entry given
the public history so far (p. 10, footnote 3). At an ongoing history only its price marginal is
used, as the law of the first post-experiment price. -/
structure PostBelief where
  /-- the conditional law of the next public entry given a history of length `n` -/
  κ : (n : ℕ) → Kernel (Hist n) Entry
  /-- each conditional law is a probability measure -/
  isMarkov : ∀ n, IsMarkovKernel (κ n)

/-- A history is ongoing if the experiment has not ended in any of its periods. -/
def Ongoing {n : ℕ} (h : Hist n) : Prop := ∀ j, (h j).2 = false

instance {n : ℕ} (h : Hist n) : Decidable (Ongoing h) := by
  unfold Ongoing; infer_instance

/-- Continuation value after waiting at history `h` under the switchback design `(S, q, δ)`
(prices `S i` with probabilities `q i`, ending probability `δ`), patience `γ`, post-experiment
belief `b`, and a candidate value function `J`: `γ E[J(h_{t+1}) | h_t]`, where the conditional law
of the next entry is the one fixed by Assumption 5 at ongoing histories and `b` afterwards. -/
noncomputable def contValue {K : ℕ} (S q : Fin (K + 1) → ℝ) (δ γ : ℝ) (b : PostBelief)
    (J : (n : ℕ) → Hist n → ℝ) {n : ℕ} (h : Hist n) : ℝ :=
  γ * (if Ongoing h then
        (1 - δ) * ∑ i, q i * J (n + 1) (Fin.snoc (α := fun _ => Entry) h ((S i).toNNReal, false))
          + δ * ∫ x, J (n + 1) (Fin.snoc (α := fun _ => Entry) h (x.1, true)) ∂(b.κ n h)
      else ∫ x, J (n + 1) (Fin.snoc (α := fun _ => Entry) h x) ∂(b.κ n h))

/-- `J` is the optimal value of a buyer with value `v` and patience `γ` (p. 11): a bounded
measurable solution of the Bellman equation `J(h_t) = max{v − p_t, γ E[J(h_{t+1}) | h_t]}` at
every nonempty public history. -/
def IsOptimalValue {K : ℕ} (S q : Fin (K + 1) → ℝ) (δ v γ : ℝ) (b : PostBelief)
    (J : (n : ℕ) → Hist n → ℝ) : Prop :=
  (∀ n, Measurable (J n)) ∧ (∃ M : ℝ, ∀ n (h : Hist n), |J n h| ≤ M) ∧
    ∀ n (h : Hist (n + 1)),
      J (n + 1) h = max (v - ((h (Fin.last n)).1 : ℝ)) (contValue S q δ γ b J h)

/-- The optimal strategy with the tie convention "buy when indifferent" (p. 11): at the public
history `h = h_t` (current price `p_t`, the last entry), the buyer buys iff
`v − p_t ≥ W*(h_t)`, the optimal continuation value after waiting. -/
def Buys {K : ℕ} (S q : Fin (K + 1) → ℝ) (δ v γ : ℝ) (b : PostBelief) {n : ℕ}
    (h : Hist (n + 1)) : Prop :=
  ∃ J, IsOptimalValue S q δ v γ b J ∧
    contValue S q δ γ b J h ≤ v - ((h (Fin.last n)).1 : ℝ)

/-- The option value of waiting (p. 15, Lemma 1): `B(p) = γ/(1−γ) · Q(p) E(p)
= γ/(1−γ) · E[(p − P)^+]` for a random experimental price `P` with `P = S i` w.p. `q i`. -/
noncomputable def optionValue {K : ℕ} (S q : Fin (K + 1) → ℝ) (γ p : ℝ) : ℝ :=
  γ / (1 - γ) * ∑ i, q i * max (p - S i) 0

/-- The ongoing experimental history whose period-`j+1` price is `S (ι j)`. -/
def expHist {K : ℕ} (S : Fin (K + 1) → ℝ) {n : ℕ} (ι : Fin n → Fin (K + 1)) : Hist n :=
  fun j => ((S (ι j)).toNNReal, false)

end SwitchbackFLD


