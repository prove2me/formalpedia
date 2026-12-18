-- Prove2me | Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy
-- name    : SelectiveDisclosure_SenderStrategy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:59.573677+00:00
-- url     : https://prove2.me/theorems/4074bb0b-629f-588a-b55d-fe47a2212875
-- title:
--   Experiments, histories H_k, naive belief π̂_h, sender behavioural strategies, receiver strategies, play laws and the sender's ex ante and continuation payoffs
-- statement:
--   **Experiments and histories** (Section 2, pp. 5-6, PDF 6-7). An experiment is $\sigma:\Theta\to\Delta(\mathbb N)$ (outcome set $S=\mathbb N$). $H_k$ is the set of sequences of $k$ (experiment, outcome) pairs. A receiver information set is $h\in H_k$, $k\ge1$: the initial pair $(\sigma_0,s_0)$ and the disclosed additional pairs in order. A sender information set is $(t,h)$: type $t$ and all pairs so far.
--
--   **Naive belief** $\hat\pi_h(\theta)\propto\pi_0(\theta)\prod_{(\sigma,s)\in h}\sigma(s\mid\theta)$.
--
--   **Sender strategy**: an initial experiment law; for type $t$ and $h\in H_k$, $1\le k\le t$, a law over the next experiment or stopping; for $h\in H_k$, $1\le k\le t+1$, a law over the disclosed subset of $\{1,\dots,k-1\}$. Randomization at each information set is countably supported. **Receiver strategy**: $\alpha:H\to\Delta(A)$.
--
--   **Payoffs.** The laws of the sender's full history and of the receiver's information set given $(\theta,t)$ follow from the strategy and $\sigma(s\mid\theta)$ (outcomes independent given $\theta$). The sender's **ex ante payoff** is $\sum_\theta\pi_0(\theta)\sum_t p(t)\,\mathbb E[u^s(a)]$ with $a\sim\alpha(h)$; continuation payoffs at the sender's experimenting and disclosure information sets average over a belief about $\theta$.
--
--   **Formalization Note.** Mixed strategies are behavioural with countably supported randomization (the sender has perfect recall; the paper's proofs pick pure strategies used with positive probability). Disclosure indices outside $\{1,\dots,k-1\}$ are ignored.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Section 2, pp. 5-6 (PDF 6-7)

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

namespace SelectiveDisclosure

/-- An experiment `σ : Θ → Δ(S)` with the countably infinite outcome set `S = ℕ`
(arXiv:2601.05914v1, Section 2, p. 5, PDF 6); `σ θ s` is `σ(s | θ)`. -/
abbrev Experiment (Θ : Type*) := Θ → PMF ℕ

/-- A finite sequence of (experiment, outcome) pairs: `h ∈ H_k` when `h.length = k`
(p. 6, PDF 7). A receiver information set is such a list with `k ≥ 1`: the initial pair
`(σ₀, s₀)` followed by the disclosed additional pairs in their order. A sender information set
(other than the initial node) is a type `t` together with such a list: the initial pair followed by
all additional pairs conducted so far. -/
abbrev Hist (Θ : Type*) := List (Experiment Θ × ℕ)

/-- A behavioural strategy of the sender (p. 6, PDF 7).
* `init` is the (mixed) choice of the initial experiment `σ₀`;
* `next t h` is the choice of the next experiment (`some σ`) or of stopping (`none`, the paper's
  `∅`) by type `t` at the sender history `h ∈ H_k`; it is used only for `1 ≤ k ≤ t`;
* `disclose t h` is the choice of the set of disclosed indices `i` (the `i`-th additional pair) by
  type `t` after the sender history `h ∈ H_k` with no further experiment, `1 ≤ k ≤ t + 1`; indices
  outside `{1, …, k − 1}` are ignored by `disclosed`.

Randomization at each information set is a countably supported distribution (`PMF`). -/
structure SenderStrategy (Θ : Type*) where
  /-- the initial experiment `σ₀` -/
  init : PMF (Experiment Θ)
  /-- the next experiment (`some σ`) or stopping (`none`) at `(t, h)` -/
  next : ℕ → Hist Θ → PMF (Option (Experiment Θ))
  /-- the disclosed subset of `{1, …, k − 1}` at `(t, h)`, `h ∈ H_k` -/
  disclose : ℕ → Hist Θ → PMF (Finset ℕ)

/-- A receiver strategy `α : H → Δ(A)` (p. 6, PDF 7). -/
abbrev ReceiverStrategy (Θ A : Type*) := Hist Θ → PMF A

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- The receiver information set produced when the sender with full history `hs` (initial pair
first) discloses the index set `D`: the initial pair followed by the additional pairs whose index
`i ∈ {1, …, k − 1}` lies in `D`, in their original order. -/
def disclosed (hs : Hist Θ) (D : Finset ℕ) : Hist Θ :=
  match hs with
  | [] => []
  | x :: rest => x :: ((rest.zipIdx 1).filter (fun y => y.2 ∈ D)).map Prod.fst

/-- Unnormalized naive likelihood `π₀(θ) Π_{(σ,s) ∈ h} σ(s | θ)`. -/
noncomputable def naiveLik (E : Environment Θ A) (h : Hist Θ) (θ : Θ) : ℝ :=
  E.π0 θ * (h.map fun x => ((x.1 θ) x.2).toReal).prod

/-- The receiver's naive belief `π̂_h` (p. 6, PDF 7): the Bayes posterior on `θ` from `π₀` treating
the pairs in `h` as all experiments conducted (independent outcomes given `θ`). It is a probability
vector whenever some state gives `h` positive likelihood, which holds at every information set of
the game (Lemma 2 and the definition of `IsPEBE` only use it there). -/
noncomputable def naiveBelief (E : Environment Θ A) (h : Hist Θ) (θ : Θ) : ℝ :=
  naiveLik E h θ / ∑ θ', naiveLik E h θ'

namespace SenderStrategy

/-- The law of the sender's full history when type `t` in state `θ` continues from the sender
history `h` with at most `n` further additional experiments, following `σs`. -/
noncomputable def addRun (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) : ℕ → Hist Θ → PMF (Hist Θ)
  | 0, h => PMF.pure h
  | n + 1, h => (σs.next t h).bind fun o =>
      match o with
      | none => PMF.pure h
      | some σ => (σ θ).bind fun s => addRun σs θ t n (h ++ [(σ, s)])

/-- The law of the receiver information set reached from the sender's disclosure node `(t, hs)`. -/
noncomputable def contDisc (σs : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) : PMF (Hist Θ) :=
  (σs.disclose t hs).map (disclosed hs)

/-- The law of the receiver information set reached from the sender's experimenting node
`(t, h)`, `h ∈ H_k` with `1 ≤ k ≤ t + 1`, in state `θ`: at most `t + 1 − k` further experiments,
then disclosure. -/
noncomputable def contExp (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) : PMF (Hist Θ) :=
  (σs.addRun θ t (t + 1 - h.length) h).bind fun hs => σs.contDisc t hs

/-- The law of the sender's full history (initial pair and all additional pairs) of type `t` in
state `θ`. -/
noncomputable def fullHistLaw (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) : PMF (Hist Θ) :=
  σs.init.bind fun σ₀ => (σ₀ θ).bind fun s₀ => σs.addRun θ t t [(σ₀, s₀)]

/-- The law of the receiver information set for type `t` in state `θ`. -/
noncomputable def recvLaw (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) : PMF (Hist Θ) :=
  σs.init.bind fun σ₀ => (σ₀ θ).bind fun s₀ => σs.contExp θ t [(σ₀, s₀)]

end SenderStrategy

/-- `E_{x ∼ q} f(x)` for a countably supported law `q` and a bounded `f` (every use has `f`
bounded, so the series converges absolutely). -/
noncomputable def expect {X : Type*} (q : PMF X) (f : X → ℝ) : ℝ := ∑' x, (q x).toReal * f x

/-- The sender's expected payoff `E_{a ∼ α(h)} uˢ(a)` at the receiver information set `h`. -/
noncomputable def recvValue (E : Environment Θ A) (α : ReceiverStrategy Θ A) (h : Hist Θ) : ℝ :=
  ∑ a, (α h a).toReal * E.us a

/-- The sender's ex ante payoff (p. 7, PDF 8; Appendix C): the expectation of `uˢ(a)` over
`θ ∼ π₀`, `t ∼ p`, nature's outcomes, the sender's randomization and the receiver's mixed
action. -/
noncomputable def senderPayoff (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ)
    (α : ReceiverStrategy Θ A) : ℝ :=
  ∑ θ, E.π0 θ * ∑' t, (p t).toReal * expect (σs.recvLaw θ t) (recvValue E α)

/-- The sender's expected continuation payoff at the experimenting information set `(t, h)` under
the belief `b` about `θ`, following `σs`. -/
noncomputable def contValueExp (E : Environment Θ A) (σs : SenderStrategy Θ)
    (α : ReceiverStrategy Θ A) (t : ℕ) (h : Hist Θ) (b : Θ → ℝ) : ℝ :=
  ∑ θ, b θ * expect (σs.contExp θ t h) (recvValue E α)

/-- The sender's expected continuation payoff at the disclosure information set `(t, hs)` under
the belief `b` about `θ`, following `σs`. -/
noncomputable def contValueDisc (E : Environment Θ A) (σs : SenderStrategy Θ)
    (α : ReceiverStrategy Θ A) (t : ℕ) (hs : Hist Θ) (b : Θ → ℝ) : ℝ :=
  ∑ θ, b θ * expect (σs.contDisc t hs) (recvValue E α)

/-- An experiment fully reveals the state: no outcome has positive probability in two distinct
states. -/
def FullyRevealing (σ : Experiment Θ) : Prop :=
  ∀ θ θ' s, σ θ s ≠ 0 → σ θ' s ≠ 0 → θ = θ'

end SelectiveDisclosure


