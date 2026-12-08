-- Prove2me | Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
-- name    : InfoCausalityGW_IC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:57.88664+00:00
-- url     : https://prove2.me/theorems/fc1a8476-0cf8-5cbf-be74-6b4f51438dd5
-- title:
--   Information-causality inequalities (2), (22), (60), (66), the deficit (C18), IC_n and set IC
-- statement:
--   For a tuple of independent boxes and database length $n$:
--   1. `SatisfiesIC n boxes`: for every value alphabet $[k]$, every (possibly correlated) database law, all message alphabets $[d],[d']$ and every general protocol, $\sum_{s<n}I(R_s:G_s\mid R_{<s})\le I(R,X,A:M')$ (Eqs. (2), (22), (66)); `SatisfiesIC_MG` with $(M',G_s)$ in place of $G_s$.
--   2. `SatisfiesIC_det`, `SatisfiesIC_MG_det`: the same over deterministic adaptive protocols with right side $I(R,A:M')$ (Eqs. (21), (36), (60)).
--   3. The deficit $\Delta(\mathbf P,\pi)=\sum_sI(R_s:G_s|R_{<s})-I(R,A:M')$ (C18) and `TupleIC`: $\Delta\le0$ for every database length, database law and deterministic protocol.
--   4. $P\in IC_n$: any number $c$ of independent copies of $P$ satisfy (1) for length $n$; $IC_\infty$: every $n$. A set $S$ satisfies IC (`ICSet`): every finite family of independent boxes from $S$ satisfies (1) for every $n$.
--   5. $I(M:M')$ for a general protocol ($M$ the message before the channel).
--
--   **Formalization Note** Each term $I(R_s:G_s|R_{<s})$ is computed in the law of Bob's question $s$ ($I(R_s:G_s):=I(R_s:G\mid S=s)$, p. 2), so the law of $S$ is irrelevant. "The IC inequality" is the correlated-input form (22) (Sec. IV); for independent entries it dominates Eq. (2). The right sides are computed in Alice's side law.
-- source:
--   arXiv:2610.06604v1, Eq. (2), p. 2; Eqs. (21)-(22), p. 6; Eq. (C18), p. 23

import Mathlib
import Definitions.hex_d6.hex_e0.Def_InfoCausalityGW_Protocol

/-!
# Information-causality inequalities and the sets `IC_n`

Pompili and Weilenmann, arXiv:2610.06604v1, Eq. (2) (p. 2), Eqs. (21)–(22) (p. 6), Eq. (60)
(p. 10), Eq. (66) (p. 11), Eq. (C18) (p. 23).

"The IC inequality" of the paper from Sec. IV on is the correlated-input form (22):
`∑_{s<n} I(R_s : G_s | R_{<s}) ≤ I(R, X, A : M')` (general protocols) or
`≤ I(R, A : M')` (deterministic protocols, where `X` is a function of `(R, A)`), each term of
the left side computed in the law of Bob's question `s` (`I(R_s : G_s) := I(R_s : G | S = s)`).
The database law is arbitrary (possibly correlated); for independent entries the left side
dominates the sum `∑_s I(R_s : G_s)` of Eq. (2).
-/

namespace InfoCausalityGW

open scoped BigOperators

noncomputable section

open Classical

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

/-! ## Deterministic protocols -/

/-- Left side of (22)/(60) for a deterministic protocol:
`∑_{s<n} I(R_s : G_s | R_{<s})`, with `G_s = guess s m' b` in the law of question `s`. -/
def detLHS {n k c d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : DetProtocol n k c d' IA IB OA OB) : ℝ :=
  ∑ s, cmi (detLaw boxes pR π s) (fun ω => ω.1 s) (fun ω => π.guess s ω.2.2.2 ω.2.2.1)
    (fun ω => prefixOf ω.1 s)

/-- Left side with `(M', G_s)` in place of `G_s`: `∑_{s<n} I(R_s : M', G_s | R_{<s})`. -/
def detLHS_MG {n k c d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : DetProtocol n k c d' IA IB OA OB) : ℝ :=
  ∑ s, cmi (detLaw boxes pR π s) (fun ω => ω.1 s)
    (fun ω => (ω.2.2.2, π.guess s ω.2.2.2 ω.2.2.1)) (fun ω => prefixOf ω.1 s)

/-- Right side `I(R, A : M')` for a deterministic protocol. -/
def detRHS {n k c d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : DetProtocol n k c d' IA IB OA OB) : ℝ :=
  mi (detAliceLaw boxes pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2)

/-- The IC deficit (C18): `Δ(P, π) = ∑_s I(R_s : G_s | R_{<s}) − I(R, A : M')`. -/
def deficit {n k c d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : DetProtocol n k c d' IA IB OA OB) : ℝ :=
  detLHS boxes pR π - detRHS boxes pR π

/-- The tuple of independent boxes `boxes` satisfies the correlated-input IC inequality (22),
`∑_{s<n} I(R_s : G_s | R_{<s}) ≤ I(R, A : M')`, for database length `n`, every value alphabet
`Fin k`, every database law, every received-message alphabet `Fin d'` and every deterministic
adaptive protocol. -/
def SatisfiesIC_det (n : ℕ) {c : ℕ} (boxes : Fin c → Behavior IA IB OA OB) : Prop :=
  ∀ (k d' : ℕ) (pR : (Fin n → Fin k) → ℝ) (π : DetProtocol n k c d' IA IB OA OB),
    IsProbVec pR → π.IsValid → detLHS boxes pR π ≤ detRHS boxes pR π

/-- As `SatisfiesIC_det`, with `(M', G_s)` in place of `G_s`. -/
def SatisfiesIC_MG_det (n : ℕ) {c : ℕ} (boxes : Fin c → Behavior IA IB OA OB) : Prop :=
  ∀ (k d' : ℕ) (pR : (Fin n → Fin k) → ℝ) (π : DetProtocol n k c d' IA IB OA OB),
    IsProbVec pR → π.IsValid → detLHS_MG boxes pR π ≤ detRHS boxes pR π

/-- The tuple `boxes` **satisfies IC** in the sense of (C18): `Δ(boxes, π) ≤ 0` for every
database length, every database distribution and every deterministic protocol. -/
def TupleIC {c : ℕ} (boxes : Fin c → Behavior IA IB OA OB) : Prop :=
  ∀ (n k d' : ℕ) (pR : (Fin n → Fin k) → ℝ) (π : DetProtocol n k c d' IA IB OA OB),
    IsProbVec pR → π.IsValid → deficit boxes pR π ≤ 0

/-! ## General protocols -/

/-- Left side `∑_{s<n} I(R_s : G_s | R_{<s})` for a general protocol. -/
def genLHS {n k c d d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k c d d' IA IB OA OB) : ℝ :=
  ∑ s, cmi (genLaw boxes pR π s) (fun ω => ω.2.2.1 s)
    (fun ω => π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1) (fun ω => prefixOf ω.2.2.1 s)

/-- Left side `∑_{s<n} I(R_s : M', G_s | R_{<s})` for a general protocol. -/
def genLHS_MG {n k c d d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k c d d' IA IB OA OB) : ℝ :=
  ∑ s, cmi (genLaw boxes pR π s) (fun ω => ω.2.2.1 s)
    (fun ω => (ω.2.2.2.2.2, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1)) (fun ω => prefixOf ω.2.2.1 s)

/-- Right side `I(R, X, A : M')` of a general protocol (`X` Alice's record of boxes and inputs). -/
def genRHS {n k c d d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k c d d' IA IB OA OB) : ℝ :=
  mi (genAliceLaw boxes pR π) (fun ω => (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1))
    (fun ω => ω.2.2.2)

/-- `I(M : M')` for a general protocol, `M = enc(R, X, A)` Alice's message before the channel. -/
def msgMI {n k c d d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k c d d' IA IB OA OB) : ℝ :=
  mi (genAliceLaw boxes pR π) (fun ω => π.enc ω.2.1 (π.recX ω.1 ω.2.1 ω.2.2.1) ω.2.2.1)
    (fun ω => ω.2.2.2)

/-- The tuple of independent boxes `boxes` satisfies information causality for database length
`n`: for every value alphabet `Fin k`, every (possibly correlated) database law, all message
alphabets `Fin d`, `Fin d'` and every general protocol,
`∑_{s<n} I(R_s : G_s | R_{<s}) ≤ I(R, X, A : M')` (Eqs. (2), (22), (66)). -/
def SatisfiesIC (n : ℕ) {c : ℕ} (boxes : Fin c → Behavior IA IB OA OB) : Prop :=
  ∀ (k d d' : ℕ) (pR : (Fin n → Fin k) → ℝ) (π : Protocol n k c d d' IA IB OA OB),
    IsProbVec pR → π.IsValid → genLHS boxes pR π ≤ genRHS boxes pR π

/-- As `SatisfiesIC`, with `(M', G_s)` in place of `G_s`. -/
def SatisfiesIC_MG (n : ℕ) {c : ℕ} (boxes : Fin c → Behavior IA IB OA OB) : Prop :=
  ∀ (k d d' : ℕ) (pR : (Fin n → Fin k) → ℝ) (π : Protocol n k c d d' IA IB OA OB),
    IsProbVec pR → π.IsValid → genLHS_MG boxes pR π ≤ genRHS boxes pR π

/-- `P ∈ IC_n`: any number `c` of independent copies of `P` satisfy information causality for
database length `n` (Sec. II). `P ∈ IC_∞` is `∀ n, InIC n P`. -/
def InIC (n : ℕ) (P : Behavior IA IB OA OB) : Prop :=
  ∀ c : ℕ, SatisfiesIC n (fun _ : Fin c => P)

/-- A set `S` of behaviours satisfies information causality for every database length (`S ⊆ IC_∞`
in the set sense of Sec. II): every finite family of independent, possibly different, boxes from
`S` satisfies information causality for every `n`. -/
def ICSet (S : Set (Behavior IA IB OA OB)) : Prop :=
  ∀ (n c : ℕ) (boxes : Fin c → Behavior IA IB OA OB), (∀ i, boxes i ∈ S) → SatisfiesIC n boxes

end

end InfoCausalityGW


