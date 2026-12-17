-- Prove2me | Definitions.hex_ae.hex_37.Def_EqTransfers_SETE
-- name    : EqTransfers_SETE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:07.564971+00:00
-- url     : https://prove2.me/theorems/ae3731a1-3a3b-5945-95e3-63f854be4e3a
-- title:
--   Payment plans, (Stability), (Compatibility), SETE and ε-approximate SETE
-- statement:
--   A payment plan is $p=(p_{i\to j})_{i\ne j}$ with $p_{i\to j}\ge0$.
--
--   1. **(Stability)**: for every $i$ and $\hat a_i\in A_i$, $\mathbb E_{a\sim\pi}[U_i(\hat a_i,a_{-i})]\le\mathbb E_{a\sim\pi}[U_i(a)]+\sum_{j\ne i}p_{j\to i}$.
--   2. **(Compatibility)**: for every $i$ and every $S_i\subseteq[N]\setminus\{i\}$, $\sum_{j\in S_i}p_{i\to j}\le\mathbb E_{a\sim\pi}[U_i(a)]-\min_{\hat a_{S_i}\in\times_{j\in S_i}A_j}\mathbb E_{a\sim\pi}[U_i(\hat a_{S_i},a_{-S_i})]$.
--   3. **SETE** (Definition 4.2): a profile $\pi$ and a payment plan $p$ satisfying (Stability) and (Compatibility).
--   4. **$\epsilon$-approximate SETE** (Definition 4.4): (Compatibility) and (Stability) with $+\epsilon$ on the right (4.1).
--   5. `pairDevMin u π i j` $=\min_{\hat a_j}\mathbb E_{a\sim\pi}[U_i(\hat a_j,a_{-j})]$ and `transferPayment u π i j` $=\mathbb E_{a\sim\pi}[U_i(a)]-\min_{\hat a_j}\mathbb E_{a\sim\pi}[U_i(\hat a_j,a_{-j})]$, the payment of (5.3) and (6.4).
--
--   **Formalization Note** The diagonal $p_{i\to i}$ is not part of the plan and is never used. The joint minimum runs over all joint pure actions, of which only the coordinates in $S_i$ matter.
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Section 4, pp. 7–9: (Stability), (Compatibility), Definitions 4.2 and 4.4; (5.1), p. 10; (5.3), p. 13

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic

namespace EqTransfers

/-!
# Payment plans, (Stability), (Compatibility), SETE and ε-approximate SETE

Liu, Farina and Ozdaglar, *Equilibrium with Internal Transfers*, arXiv:2606.20960v1,
Section 4 (pp. 7–9): (Stability), (Compatibility), Definition 4.2 (SETE), Definition 4.4
(ε-approximate SETE); the pairwise right-hand side of (5.1) (p. 10), also the payment formula of
(5.3) (p. 13) and (6.4) (p. 17).

**Formalization Note.**
* A payment plan `p = (p_{i→j})_{i≠j}` is a function `p : Fin N → Fin N → ℝ`, `p i j = p_{i→j}`;
  `IsPaymentPlan p` asks `p i j ≥ 0` for `i ≠ j` (Definition 4.2). The diagonal `p i i` is not
  part of the plan and is never used.
* (Stability): for every `i` and every pure deviation `â_i`,
  `E_{a∼π}[U_i(â_i, a_{-i})] ≤ E_{a∼π}[U_i(a)] + ∑_{j≠i} p_{j→i}` (the paper's `max_{â_i}` is
  written as "for every `â_i`").
* (Compatibility): for every `i` and every subset `S_i ⊆ [N] ∖ {i}` (the empty set included),
  `∑_{j∈S_i} p_{i→j} ≤ E_{a∼π}[U_i(a)] − min_{â_{S_i}} E_{a∼π}[U_i(â_{S_i}, a_{-S_i})]`, the
  minimum over joint pure actions of `S_i`, the other players drawn from `π_{-S_i}`
  (`jointDevMin`). The minimum is taken over all `b : ∀ j, S j`; only `b` restricted to `S_i`
  matters, so this is the minimum over `×_{j∈S_i} A_j`.
* `pairDevMin u π i j = min_{â_j ∈ A_j} E_{a∼π}[U_i(â_j, a_{-j})]` and
  `transferPayment u π i j = E_{a∼π}[U_i(a)] − pairDevMin u π i j` (the right-hand side of (5.1),
  and the payment of (5.3) and (6.4)).
* An ε-approximate SETE (Definition 4.4) keeps (Compatibility) exactly and relaxes only
  (Stability) by `+ ε` (4.1).
-/

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- A payment plan: nonnegative payments `p_{i→j} ≥ 0` for `i ≠ j` (Definition 4.2). -/
def IsPaymentPlan (p : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 ≤ p i j

/-- (Stability), p. 8: `max_{â_i} E_{a∼π}[U_i(â_i, a_{-i})] ≤ E_{a∼π}[U_i(a)] + ∑_{j≠i} p_{j→i}`
for every player `i`. -/
def Stability (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (p : Fin N → Fin N → ℝ) : Prop :=
  ∀ i (c : S i), AGT.expectedPayoff u (unilDev π i c) i ≤
    AGT.expectedPayoff u π i + ∑ j ∈ univ.erase i, p j i

/-- `min_{â_T ∈ ×_{j∈T} A_j} E_{a∼π}[U_i(â_T, a_{-T})]`: player `i`'s worst expected utility
when the players of `T` jointly deviate to a pure action and the others follow `π`. -/
def jointDevMin (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (i : Fin N)
    (T : Finset (Fin N)) : ℝ :=
  univ.inf' univ_nonempty (fun b : (∀ j, S j) => AGT.expectedPayoff u (devProfile π T b) i)

/-- (Compatibility), p. 8: for every player `i` and every `S_i ⊆ [N] ∖ {i}`,
`∑_{j∈S_i} p_{i→j} ≤ E_{a∼π}[U_i(a)] − min_{â_{S_i}} E_{a∼π}[U_i(â_{S_i}, a_{-S_i})]`. -/
def Compatibility (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ)
    (p : Fin N → Fin N → ℝ) : Prop :=
  ∀ i, ∀ T ⊆ univ.erase i, ∑ j ∈ T, p i j ≤ AGT.expectedPayoff u π i - jointDevMin u π i T

/-- Self-Enforcing Transfer Equilibrium (Definition 4.2, p. 8): a profile `π` and a
(nonnegative) payment plan `p` satisfying (Stability) and (Compatibility). -/
def IsSETE (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (p : Fin N → Fin N → ℝ) : Prop :=
  AGT.IsMixedProfile π ∧ IsPaymentPlan p ∧ Stability u π p ∧ Compatibility u π p

/-- ε-approximate SETE (Definition 4.4, p. 9): (Compatibility) and the ε-approximate (Stability)
constraint (4.1). -/
def IsApproxSETE (u : Fin N → (∀ i, S i) → ℝ) (ε : ℝ) (π : ∀ i, S i → ℝ)
    (p : Fin N → Fin N → ℝ) : Prop :=
  AGT.IsMixedProfile π ∧ IsPaymentPlan p ∧
    (∀ i (c : S i), AGT.expectedPayoff u (unilDev π i c) i ≤
      AGT.expectedPayoff u π i + ∑ j ∈ univ.erase i, p j i + ε) ∧
    Compatibility u π p

/-- `min_{â_j ∈ A_j} E_{a∼π}[U_i(â_j, a_{-j})]`. -/
def pairDevMin (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (i j : Fin N) : ℝ :=
  univ.inf' univ_nonempty (fun c : S j => AGT.expectedPayoff u (unilDev π j c) i)

/-- The payment `p_{i→j} = E_{a∼π}[U_i(a)] − min_{â_j ∈ A_j} E_{a∼π}[U_i(â_j, a_{-j})]`
of (5.3) and (6.4) (the right-hand side of (5.1)). -/
def transferPayment (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (i j : Fin N) : ℝ :=
  AGT.expectedPayoff u π i - pairDevMin u π i j

end EqTransfers


