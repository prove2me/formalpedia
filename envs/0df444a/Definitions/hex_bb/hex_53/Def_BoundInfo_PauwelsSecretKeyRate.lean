-- Prove2me | Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
-- name    : BoundInfo_PauwelsSecretKeyRate
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T03:35:30.362806+00:00
-- url     : https://prove2.me/theorems/bb53acad-66bd-5a7b-a7c0-3ee58b22cf5e
-- title:
--   The secret-key rate $S(X;Y\|Z)$ with interactive public discussion
-- statement:
--   Alice sees $X^n$, Bob $Y^n$ and Eve $Z^n$ of $n$ independent copies of a source $P_{XYZ}$. Alice and Bob have private randomness and exchange an arbitrary finite-round authenticated public transcript $F$, which Eve reads. They output keys $K_A,K_B\in\mathcal K_n$. A sequence of protocols ($n=0,1,2,\dots$) is a **secret-key agreement** if $P(K_A\ne K_B)\to0$, $\log_2|\mathcal K_n|-H(K_A)\to0$ and $I(K_A;Z^n,F)\to0$ (strong secrecy). Its rate is $\liminf_n\frac1n\log_2|\mathcal K_n|$. The **secret-key rate** $S(X;Y\|Z)$ is the supremum of the rates of all secret-key agreements (Appendix A, p. 8).
--
--   A protocol (`KeyProtocol`) has private randomness in `Fin a`, `Fin b` with laws `pA`, `pB`; `rounds` public messages in `Fin M`; round $i$ is sent by Alice if $i$ is even and by Bob if $i$ is odd, as a function of the sender's input block, private randomness and the messages so far; the keys in `Fin K` are functions of the party's input, randomness and the whole transcript.
--
--   **Formalization Note** Alternating rounds lose nothing (a round may be unused), and a finite private-randomness set with a real-valued law realizes every randomized strategy of finitely many finite-alphabet rounds (it is a mixture of finitely many deterministic ones). The supremum and the `liminf` are taken in `EReal`, where they are the true ones. The one-key protocol is always a secret-key agreement, so $S\ge0$.
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Appendix A, p. 8

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical Filter Topology

noncomputable section

/-!
The secret-key rate `S(X;Y‖Z)` of a finite source `P_{XYZ}` (Pauwels, Gisin, Renner,
arXiv:2607.25838v2, Appendix A, p. 8; p. 1): Alice sees `Xⁿ`, Bob `Yⁿ`, Eve `Zⁿ` of `n`
independent copies; Alice and Bob have private randomness and exchange an arbitrary finite-round
authenticated public transcript `F`, which Eve reads; they output keys `K_A, K_B ∈ K_n`.
Requirements: `P(K_A ≠ K_B) → 0`, `log|K_n| − H(K_A) → 0` and `I(K_A; Zⁿ, F) → 0`; the rate is
`liminf (1/n) log|K_n|` and `S` is the supremum of achievable rates.
-/

namespace BoundInfo

/-- The first `i` messages of a transcript `t`. -/
def transcriptPrefix {R M : ℕ} (t : Fin R → Fin M) (i : ℕ) : List (Fin M) :=
  (List.ofFn t).take i

/-- An interactive public-discussion key-agreement protocol on blocklength `n`.

* Alice's private randomness takes values in `Fin a` with law `pA`, Bob's in `Fin b` with law
  `pB`. (Every behavioural randomized strategy of finitely many rounds with finite message
  alphabets is a mixture of finitely many deterministic ones, so finite private randomness with
  real-valued laws is no restriction.)
* There are `rounds` rounds, messages in `Fin M`. Round `i` is sent by Alice if `i` is even and
  by Bob if `i` is odd; the message is a function of the sender's input block, private
  randomness and the transcript so far (a list of the previous `i` messages). Rounds alternate,
  and a round may be unused, so every finite-round interaction is of this form.
* The keys take values in `K_n = Fin K`; `K_A` is a function of Alice's input, randomness and the
  whole transcript, `K_B` likewise for Bob. -/
structure KeyProtocol (X Y : Type*) (n : ℕ) where
  a : ℕ
  b : ℕ
  rounds : ℕ
  M : ℕ
  K : ℕ
  pA : Fin a → ℝ
  pB : Fin b → ℝ
  msgA : ℕ → (Fin n → X) → Fin a → List (Fin M) → Fin M
  msgB : ℕ → (Fin n → Y) → Fin b → List (Fin M) → Fin M
  keyA : (Fin n → X) → Fin a → (Fin rounds → Fin M) → Fin K
  keyB : (Fin n → Y) → Fin b → (Fin rounds → Fin M) → Fin K

namespace KeyProtocol

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ}

/-- Validity: the private randomness laws are probability laws and the key set is nonempty. -/
def IsValid (π : KeyProtocol X Y n) : Prop :=
  IsLaw π.pA ∧ IsLaw π.pB ∧ 0 < π.K

/-- `t` is the transcript produced on inputs `xs, ys` and private randomness `ra, rb`: every
message is the one prescribed by the speaker of its round given the preceding messages. -/
def Produces (π : KeyProtocol X Y n) (xs : Fin n → X) (ys : Fin n → Y) (ra : Fin π.a)
    (rb : Fin π.b) (t : Fin π.rounds → Fin π.M) : Prop :=
  ∀ i : Fin π.rounds,
    t i = if Even (i : ℕ) then π.msgA i xs ra (transcriptPrefix t i)
      else π.msgB i ys rb (transcriptPrefix t i)

/-- Joint law of `((K_A, K_B), (Zⁿ, F))` when the protocol runs on `n` i.i.d. copies of the
source `P`. -/
def law (P : X × Y × Z → ℝ) (π : KeyProtocol X Y n) :
    (Fin π.K × Fin π.K) × ((Fin n → Z) × (Fin π.rounds → Fin π.M)) → ℝ :=
  fun w => ∑ xs : Fin n → X, ∑ ys : Fin n → Y, ∑ ra : Fin π.a, ∑ rb : Fin π.b,
    (∏ i, P (xs i, ys i, w.2.1 i)) * π.pA ra * π.pB rb *
      (if π.Produces xs ys ra rb w.2.2 ∧ π.keyA xs ra w.2.2 = w.1.1 ∧ π.keyB ys rb w.2.2 = w.1.2
        then 1 else 0)

/-- `P(K_A ≠ K_B)`. -/
def errorProb (P : X × Y × Z → ℝ) (π : KeyProtocol X Y n) : ℝ :=
  ∑ w, if w.1.1 ≠ w.1.2 then π.law P w else 0

/-- Law of Alice's key `K_A`. -/
def keyLawA (P : X × Y × Z → ℝ) (π : KeyProtocol X Y n) : Fin π.K → ℝ :=
  fun ka => ∑ kb, ∑ e, π.law P ((ka, kb), e)

/-- Eve's information `I(K_A; Zⁿ, F)` about Alice's key. -/
def leakage (P : X × Y × Z → ℝ) (π : KeyProtocol X Y n) : ℝ :=
  mutualInfo (fun q : Fin π.K × ((Fin n → Z) × (Fin π.rounds → Fin π.M)) =>
    ∑ kb, π.law P ((q.1, kb), q.2))

end KeyProtocol

/-- A sequence of protocols, one for every blocklength `n`, is a secret-key agreement for the
source `P` (Appendix A, p. 8): each protocol is valid, `P(K_A ≠ K_B) → 0`,
`log₂|K_n| − H(K_A) → 0` and `I(K_A; Zⁿ, F) → 0` (strong secrecy). -/
def IsSecretKeySeq {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : X × Y × Z → ℝ) (π : (n : ℕ) → KeyProtocol X Y n) : Prop :=
  (∀ n, (π n).IsValid) ∧
    Tendsto (fun n => (π n).errorProb P) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.logb 2 ((π n).K : ℝ) - entropy ((π n).keyLawA P)) atTop (𝓝 0) ∧
    Tendsto (fun n => (π n).leakage P) atTop (𝓝 0)

/-- The rate `liminf_{n→∞} (1/n) log₂ |K_n|` of a protocol sequence, in `EReal` (a genuine
`liminf`; no boundedness is presupposed). -/
def keyRate {X Y : Type*} (π : (n : ℕ) → KeyProtocol X Y n) : EReal :=
  liminf (fun n : ℕ => ((Real.logb 2 ((π n).K : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop

/-- The secret-key rate `S(X;Y‖Z)`: the supremum of the rates of all secret-key agreement
sequences for `P` (Appendix A, p. 8). The trivial one-key protocol is always such a sequence,
so the supremum is over a nonempty set and is `≥ 0`. -/
def secretKeyRate {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (P : X × Y × Z → ℝ) :
    EReal :=
  ⨆ (π : (n : ℕ) → KeyProtocol X Y n) (_ : IsSecretKeySeq P π), keyRate π

end BoundInfo


