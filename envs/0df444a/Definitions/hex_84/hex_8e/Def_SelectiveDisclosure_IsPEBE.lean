-- Prove2me | Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
-- name    : SelectiveDisclosure_IsPEBE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:52.774824+00:00
-- url     : https://prove2.me/theorems/848e4938-87b2-5536-b30a-5eea3077feac
-- title:
--   Perfect Extended Bayesian Equilibrium of the selective-disclosure game: conditional probability systems, conditions 1-3 of Definition 3, beliefs and on-path information sets
-- statement:
--   **CPS** (footnote 8; Appendix A). $\nu(\cdot\mid B)$ for nonempty $B\subseteq\Omega$ (feasible plays) is a probability distribution on $B$, and $\nu(C\mid B)\nu(B\mid A)=\nu(C\mid A)$ for $C\subseteq B\subseteq A$, $B\ne\emptyset$.
--
--   **Induced by $\sigma_s$** (conditions 2-3 of Definition 3, pp. 20-21). Nature draws $(\theta,t)$ with probability $\pi_0(\theta)p(t)$; at every existing node each action has the strategy's probability and each outcome $s$ of $\sigma$ in state $\theta$ has probability $\sigma(s\mid\theta)$; at every sender information set, for two nodes $x,y$, a common action and signal, $\mu(x'\mid x',y')\,q(s\mid y)\,\mu(y\mid x,y)=\mu(y'\mid x',y')\,q(s\mid x)\,\mu(x\mid x,y)$.
--
--   **PEBE** (Section 2, p. 7; Definition 3): $(\sigma_s,\alpha,\nu)$ with $\nu$ a CPS induced by $\sigma_s$; at every receiver information set $h$ every action played is in $A^*(\mu(\cdot\mid h))$; the sender's strategy is optimal ex ante and at every experimenting and disclosure information set given the belief $\mu(\cdot\mid\cdot)$ there, against every sender strategy. Beliefs about $(\theta,t)$ are $\mu(\cdot\mid h)=\nu(\cdot\mid Z(h))$; Bayes rule on the path follows from the CPS.
--
--   $h$ is **on path** if some $(\theta,t)$ with $p(t)>0$ reaches it with positive probability.
--
--   **Formalization Note.** The CPS is an all-set, countably additive conditional probability kernel, with no atomicity or countable-support restriction. The receiver's final move is not part of the play, so condition 2 for the receiver is the use of $\alpha$ in payoffs and condition 3 at the receiver's information sets is vacuous. Ratios in condition 3 are cross-multiplied.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Section 2, p. 7 (PDF 8), footnote 8; Appendix A, Definition 3, pp. 20-21 (PDF 21-22)

import Mathlib
import Definitions.hex_a1.hex_f4.Def_SelectiveDisclosure_Play

namespace SelectiveDisclosure

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- An all-set conditional probability kernel.  `ν B C` is `ν(C | B)`.  The paper defines
its CPS on the full power set of the (generally uncountable) terminal-node set, rather than on a
chosen σ-algebra, so this representation deliberately does not impose atomic or countable-support
conditions. -/
abbrev ConditionalLaw (X : Type*) := Set X → Set X → ENNReal

/-- A conditional probability system on the feasible plays `Ω` (footnote 8, p. 7, PDF 8;
Appendix A, p. 20, PDF 21).  For every nonempty `B ⊆ Ω`, `ν B` is a countably additive
probability distribution concentrated on `B`; and the CPS chain rule holds. -/
structure IsCPS (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) : Prop where
  empty : ∀ B ⊆ feasibleSet p, B.Nonempty → ν B ∅ = 0
  univ : ∀ B ⊆ feasibleSet p, B.Nonempty → ν B Set.univ = 1
  iUnion : ∀ B ⊆ feasibleSet p, B.Nonempty → ∀ C : ℕ → Set (Play Θ),
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) → ν B (⋃ i, C i) = ∑' i, ν B (C i)
  supported : ∀ B ⊆ feasibleSet p, B.Nonempty → ν B B = 1
  chain : ∀ C B A', C ⊆ B → B ⊆ A' → A' ⊆ feasibleSet p → B.Nonempty →
    ν B C * ν A' B = ν A' C

/-- Condition 3 of Definition 3 for two nodes `x, y` of one information set (plays through them:
`X`, `Y`), one action and one signal (successor plays `X'`, `Y'`, signal probabilities `qx`, `qy`),
in cross-multiplied form:
`μ(x'|x',y') q(s|a,y) μ(y|x,y) = μ(y'|x',y') q(s|a,x) μ(x|x,y)`. -/
def OddsCond (ν : ConditionalLaw (Play Θ)) (X Y X' Y' : Set (Play Θ)) (qx qy : ENNReal) :
    Prop :=
  ν (X' ∪ Y') X' * qy * ν (X ∪ Y) Y =
    ν (X' ∪ Y') Y' * qx * ν (X ∪ Y) X

/-- The CPS `ν` is induced by the sender strategy `σs` (conditions 2 and 3 of Definition 3,
pp. 20-21, PDF 21-22, for this game): nature draws `(θ, t)` with probability `π₀(θ) p(t)`; at
every existing node, each action is taken with the strategy's probability and each outcome of an
experiment `σ` in state `θ` occurs with probability `σ(s | θ)` (condition 2); and at every sender
information set, the odds between two nodes after a common action and signal are the prior odds
times the likelihood ratio (condition 3). Disclosure choices have deterministic successors. -/
structure IsInduced (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ)
    (ν : ConditionalLaw (Play Θ)) : Prop where
  root : ∀ θ t, ν (feasibleSet p) (nodeSet p θ t []) = E.prior θ * p t
  init : ∀ θ t σ₀ s₀, (nodeSet p θ t []).Nonempty →
    ν (nodeSet p θ t []) (nodeSet p θ t [(σ₀, s₀)]) = σs.init σ₀ * σ₀ θ s₀
  exp : ∀ θ t h σ s, h ≠ [] → h.length ≤ t → (nodeSet p θ t h).Nonempty →
    ν (nodeSet p θ t h) (nodeSet p θ t (h ++ [(σ, s)])) =
      σs.next t h (some σ) * σ θ s
  stop : ∀ θ t h, h ≠ [] → h.length ≤ t → (nodeSet p θ t h).Nonempty →
    ν (nodeSet p θ t h) (discSet p θ t h) = σs.next t h none
  disc : ∀ θ t hs D, (discSet p θ t hs).Nonempty →
    ν (discSet p θ t hs) (leafSet p θ t hs D) = σs.disclose t hs D
  odds_init : ∀ θ θ' t t' σ₀ s₀,
    OddsCond ν (nodeSet p θ t []) (nodeSet p θ' t' []) (nodeSet p θ t [(σ₀, s₀)])
      (nodeSet p θ' t' [(σ₀, s₀)]) (σ₀ θ s₀) (σ₀ θ' s₀)
  odds_exp : ∀ θ θ' t h σ s, h ≠ [] → h.length ≤ t →
    OddsCond ν (nodeSet p θ t h) (nodeSet p θ' t h) (nodeSet p θ t (h ++ [(σ, s)]))
      (nodeSet p θ' t (h ++ [(σ, s)])) (σ θ s) (σ θ' s)
  odds_stop : ∀ θ θ' t h, h ≠ [] → h.length ≤ t →
    OddsCond ν (nodeSet p θ t h) (nodeSet p θ' t h) (discSet p θ t h) (discSet p θ' t h) 1 1
  odds_disc : ∀ θ θ' t hs D,
    OddsCond ν (discSet p θ t hs) (discSet p θ' t hs) (leafSet p θ t hs D)
      (leafSet p θ' t hs D) 1 1

/-- The receiver's belief `μ(θ | h)` about the state at the information set `h`. -/
noncomputable def recvBelief (ν : ConditionalLaw (Play Θ)) (p : PMF ℕ) (h : Hist Θ)
    (θ : Θ) : ℝ :=
  (ν (recvInfo p h) {P | P.θ = θ}).toReal

/-- The sender's belief about the state at the experimenting information set `(t, h)`. -/
noncomputable def senderBelief (ν : ConditionalLaw (Play Θ)) (p : PMF ℕ) (t : ℕ)
    (h : Hist Θ) (θ : Θ) : ℝ :=
  (ν (senderInfo p t h) (nodeSet p θ t h)).toReal

/-- The sender's belief about the state at the disclosure information set `(t, hs)`. -/
noncomputable def senderDiscBelief (ν : ConditionalLaw (Play Θ)) (p : PMF ℕ) (t : ℕ)
    (hs : Hist Θ) (θ : Θ) : ℝ :=
  (ν (senderDiscInfo p t hs) (discSet p θ t hs)).toReal

/-- A Perfect Extended Bayesian Equilibrium (PEBE) of the selective-disclosure game with type
distribution `p` (Section 2, p. 7, PDF 8, footnote 8; Appendix A, Definition 3, pp. 20-21,
PDF 21-22): an extended assessment `(σs, α, ν)` — a sender strategy, a receiver strategy and a CPS
on the feasible plays — such that
* `ν` is an all-set CPS induced by `σs` (conditions 2 and 3; Bayes rule on the path follows);
* (condition 1, receiver) at every receiver information set `h`, every action played is optimal
  for the receiver's belief `μ(· | h)` about `θ`;
* (condition 1, sender) `σs` is optimal at the initial node (ex ante, against every sender
  strategy) and at every experimenting and every disclosure information set, given the sender's
  belief `μ(· | ·)` there and the receiver's strategy. -/
def IsPEBE (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
    (ν : ConditionalLaw (Play Θ)) : Prop :=
  IsCPS p ν ∧ IsInduced E p σs ν ∧
  (∀ h : Hist Θ, (recvInfo p h).Nonempty → ∀ a, α h a ≠ 0 → a ∈ E.Astar (recvBelief ν p h)) ∧
  (∀ σs' : SenderStrategy Θ, senderPayoff E p σs' α ≤ senderPayoff E p σs α) ∧
  (∀ (t : ℕ) (h : Hist Θ), h ≠ [] → (senderInfo p t h).Nonempty → ∀ σs' : SenderStrategy Θ,
    contValueExp E σs' α t h (senderBelief ν p t h) ≤
      contValueExp E σs α t h (senderBelief ν p t h)) ∧
  (∀ (t : ℕ) (hs : Hist Θ), (senderDiscInfo p t hs).Nonempty → ∀ σs' : SenderStrategy Θ,
    contValueDisc E σs' α t hs (senderDiscBelief ν p t hs) ≤
      contValueDisc E σs α t hs (senderDiscBelief ν p t hs))

/-- The receiver information set `h` is on the equilibrium path of `σs` under `p`: some state and
some type of positive probability reach it with positive probability. -/
def OnPath (p : PMF ℕ) (σs : SenderStrategy Θ) (h : Hist Θ) : Prop :=
  ∃ θ t, p t ≠ 0 ∧ σs.recvLaw θ t h ≠ 0

end SelectiveDisclosure


