-- Prove2me | Definitions.hex_a1.hex_f4.Def_SelectiveDisclosure_Play
-- name    : SelectiveDisclosure_Play
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:51.653486+00:00
-- url     : https://prove2.me/theorems/a1f4d4cb-cb0a-5726-bc2a-ca3da3cba44d
-- title:
--   Plays of the selective-disclosure game and its nodes and information sets as sets of plays
-- statement:
--   A **play** (up to the receiver's move) is $(\theta,t,h_s,D)$: the state, the type, the sender's full history $h_s$ (initial pair first) and the disclosed index set. It is **feasible** under $p$ if $p(t)>0$, $1\le|h_s|\le t+1$, every realized outcome has positive probability in state $\theta$, and $D\subseteq\{1,\dots,|h_s|-1\}$.
--
--   Nodes are identified with the sets of feasible plays through them (Appendix A's $Z(\cdot)$): the sender's experimenting node $(\theta,t,h)$ (plays whose history extends $h$; $h=[]$ is the initial node after nature drew $(\theta,t)$), the disclosure node $(\theta,t,h_s)$, the receiver's decision node $(\theta,t,h_s,D)$. Information sets: the sender's $(t,h)$ and $(t,h_s)$ (nodes differing only in $\theta$) and the receiver's $h$ (plays whose disclosed history is $h$).
--
--   **Formalization Note.** A successor node exists only for an outcome of positive probability, and only types in $\mathrm{supp}(p)$ occur (footnote 8: $\Omega$ is the set of feasible terminal nodes); see the PEBE definition.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Section 2, pp. 5-6 (PDF 6-7); footnote 8, p. 7 (PDF 8); Appendix A, p. 20 (PDF 21)

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy

namespace SelectiveDisclosure

/-- A play of the selective-disclosure game up to the receiver's move (arXiv:2601.05914v1,
Section 2, pp. 5-6, PDF 6-7; Appendix A, p. 20, PDF 21): the state `θ`, the sender's type `t`, the
sender's full history `hs` (the initial pair `(σ₀, s₀)` followed by every additional pair) and the
disclosed index set `D`. A node of the game tree is identified with the set of plays through it. -/
structure Play (Θ : Type*) where
  /-- the state -/
  θ : Θ
  /-- the sender's type (capacity for additional experiments) -/
  t : ℕ
  /-- the sender's full history -/
  hs : Hist Θ
  /-- the disclosed indices -/
  D : Finset ℕ

namespace Play

variable {Θ : Type*}

/-- A feasible play under the type distribution `p`: the type has positive probability, the sender
ran the initial experiment and at most `t` additional ones, every realized outcome has positive
probability in the play's state (a successor node exists only for an outcome of positive
probability), and the disclosed indices lie in `{1, …, k − 1}`. -/
def Feasible (p : PMF ℕ) (P : Play Θ) : Prop :=
  p P.t ≠ 0 ∧ P.hs ≠ [] ∧ P.hs.length ≤ P.t + 1 ∧ (∀ x ∈ P.hs, x.1 P.θ x.2 ≠ 0) ∧
    P.D ⊆ Finset.Icc 1 (P.hs.length - 1)

/-- The set `Ω` of feasible plays. -/
def feasibleSet (p : PMF ℕ) : Set (Play Θ) := {P | Feasible p P}

/-- The sender's experimenting node `(θ, t, h)` (for `h = []`, the sender's initial node after
nature drew `(θ, t)`), as the set of feasible plays through it. -/
def nodeSet (p : PMF ℕ) (θ : Θ) (t : ℕ) (h : Hist Θ) : Set (Play Θ) :=
  {P | Feasible p P ∧ P.θ = θ ∧ P.t = t ∧ h <+: P.hs}

/-- The sender's disclosure node `(θ, t, hs)` (no further experiment after the full history `hs`). -/
def discSet (p : PMF ℕ) (θ : Θ) (t : ℕ) (hs : Hist Θ) : Set (Play Θ) :=
  {P | Feasible p P ∧ P.θ = θ ∧ P.t = t ∧ P.hs = hs}

/-- The receiver's decision node reached from the disclosure node `(θ, t, hs)` by disclosing `D`. -/
def leafSet (p : PMF ℕ) (θ : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Set (Play Θ) :=
  {P | Feasible p P ∧ P.θ = θ ∧ P.t = t ∧ P.hs = hs ∧ P.D = D}

/-- The sender's experimenting information set `(t, h)`, `h ≠ []`: its nodes differ only in `θ`. -/
def senderInfo (p : PMF ℕ) (t : ℕ) (h : Hist Θ) : Set (Play Θ) :=
  {P | Feasible p P ∧ P.t = t ∧ h <+: P.hs}

/-- The sender's disclosure information set `(t, hs)`. -/
def senderDiscInfo (p : PMF ℕ) (t : ℕ) (hs : Hist Θ) : Set (Play Θ) :=
  {P | Feasible p P ∧ P.t = t ∧ P.hs = hs}

/-- The receiver's information set `h ∈ H`: the feasible plays whose disclosed history is `h`. -/
def recvInfo (p : PMF ℕ) (h : Hist Θ) : Set (Play Θ) :=
  {P | Feasible p P ∧ disclosed P.hs P.D = h}

end Play

end SelectiveDisclosure


