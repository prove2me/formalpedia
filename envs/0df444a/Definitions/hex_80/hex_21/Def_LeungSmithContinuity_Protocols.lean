-- Prove2me | Definitions.hex_80.hex_21.Def_LeungSmithContinuity_Protocols
-- name    : LeungSmithContinuity_Protocols
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:13.843815+00:00
-- url     : https://prove2.me/theorems/8021aa6d-a5af-5cb2-bf50-ea9a0af4ad8f
-- title:
--   $n$-use protocols with two-way or back classical communication; $Q_2(\mathcal N)$ and $Q_B(\mathcal N)$ (Definitions 9, 10)
-- statement:
--   Let $\mathcal N:A'\to B$ be a finite-dimensional channel. An **$n$-use protocol** $P_n$ transmitting the $K$-dimensional system $C_n$ is the composition, in order, of $A_0,M_{\to0},\mathcal N,B_1,M_{\leftarrow1},A_1,\dots,A_{n-1},M_{\to(n-1)},\mathcal N,B_n,M_{\leftarrow n}$, followed by Bob's final decoding into $C_n$:
--
--   - Alice holds $C_n$ and an auxiliary system $M_a$ (initially $|a_0\rangle$). In round $i$ she applies a finite-outcome instrument from $C_nM_a$ to $C_nM_a\otimes A'$, depending on all earlier forward and backward messages; its outcome $f_i$ is the forward message $M_{\to i}$, and $A'$ is the input of the $(i+1)$-th use of $\mathcal N$.
--   - Bob holds an auxiliary system $M_b$ (initially $|b_0\rangle$). After the $(i+1)$-th use he applies an instrument from $M_b\otimes B$ to $M_b$, depending on all earlier messages and on $f_i$; its outcome $g_{i+1}$ is the backward message $M_{\leftarrow(i+1)}$.
--   - At the end Bob applies a channel $M_b\to C_n$ that may depend on all messages; Alice's system is discarded.
--
--   The protocol's channel $P_n$ on $C_n$ is the sum over all message transcripts of the composed operations. **Definition 9**: $R$ is achievable with two-way assistance if for every $\varepsilon>0$ there is $n_\varepsilon$ such that for all $n\ge n_\varepsilon$ there is an $n$-use protocol with $\log\dim C_n\ge nR$ and $\|(P_n\otimes I_A)(\psi)-\psi\|_1\le\varepsilon$ for every finite reference system $A$ and every state $\psi$ on $C_n\otimes A$; $Q_2(\mathcal N)$ is the supremum of the achievable rates. **Definition 10**: $Q_B(\mathcal N)$ is defined in the same way with the forward messages $M_{\to i}$ omitted (a one-letter forward alphabet).
--
--   **Formalization Note.** Instruments are given by Kraus operators, all over one finite Kraus index type (padding with zero operators loses nothing); messages range over finite alphabets $F$ (forward) and $G$ (backward). Histories are transcripts with the entries from round $i$ on replaced by `none`, so no operation depends on a later message. Each party's memory is one finite system for the whole protocol and its initial state a basis state; any initial state and any growth of memory is realized by the first operations, so the set of protocol channels is that of the paper. Alice's last step $A_n$ acts only on her discarded register and is omitted. $Q_2$, $Q_B$ are real suprema; the rate sets are nonempty ($R\le0$, $K=1$) and bounded by $\log\min(d_{\mathrm{in}},d_{\mathrm{out}})$.
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Sec. II.C, Definitions 9 and 10, p. 5

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

/-!
# n-use protocols with classical assistance; the capacities `Q₂` and `Q_B` (Definitions 9, 10)

Leung, Smith, *Continuity of quantum channel capacities*, arXiv:0810.4931v2, Sec. II.C, p. 5:

"we introduce the notion of an n-use protocol `P_n` … we consider a system `C_n` which holds the
quantum information to be sent. We use the same symbol to denote Bob's quantum system which holds
the quantum data in his possession at the end of the protocol. `P_n` is a composition of the
following steps (in order of being performed): `A_0, M→0, N, B_1, M←1, A_1, M→1, N, B_2, M←2, ⋯
A_{n−1}, M→(n−1), N, B_n, M←n, A_n`. Here, each `A_i` is performed by the sender Alice on `C_n` and
her auxiliary system after the i-th channel use, and each produces an extra system `A'` as an input
to the (i+1)-th channel use. Each `M→i` transmits classical communication from Alice to the
receiver Bob. Each `B_i` is performed by Bob on his auxiliary system and all `i` systems cumulated
from the channel uses. Each generates some classical outcome to be sent to Alice in the step `M←i`."

**Definition 9.** "… a rate `R` is ε-2-way-achievable if there is an `n_ε` such that for all
`n ≥ n_ε` there is an n-use protocol `P_n` such that for any auxiliary reference system `A`,
`ψ ∈ C_n ⊗ A`, `‖P_n ⊗ I(ψ) − ψ‖₁ ≤ ε` and `log dim H_{C_n} ≥ nR`. … A rate is achievable if it is
ε-achievable for all `ε > 0`. … `Q₂(N)` is the supremum over achievable rates."

**Definition 10.** "An n-use protocol in this setting is similar to that with two-way assistance,
except that `M→i` are omitted."

## Encoding

* The code system `C_n` is `ℂ^K` (`Fin K`). Alice's register is `C_n ⊗ M_a` (her auxiliary system
  `M_a` starts in the basis state `|a₀⟩`); Bob's register is `M_b`, starting in `|b₀⟩`. Any initial
  auxiliary state can be prepared by the parties' first operations, and any finite memory size is
  allowed (the types `M_a`, `M_b` are part of the protocol), so Bob may keep every channel output.
* Round `i` (`i = 0, …, n−1`) is `A_i, M→i, N, B_{i+1}, M←(i+1)`: Alice applies a finite-outcome
  instrument `{A_{i,h,f}}_f` (Kraus operators `C_n M_a → C_n M_a ⊗ A'`) whose outcome `f` is the
  forward message; `A'` passes through `N`; Bob applies an instrument `{B_{i,h,f,g}}_g` (Kraus
  operators `M_b ⊗ B → M_b`) whose outcome `g` is the backward message. The transcript is
  `τ : Fin n → F × G` with `τ i = (f_i, g_{i+1})`. Alice's instrument in round `i` may depend on the
  history `τ j`, `j < i` (all earlier forward and backward messages); Bob's on that history and on
  the current forward message `f_i`. Histories are passed as `Fin n → Option (F × G)` with the
  entries `j ≥ i` set to `none`, so no operation can depend on a later message.
* After `B_n` Bob applies a decoding channel `M_b → C_n` that may depend on the whole transcript (his
  own last step; Alice's last step `A_n` acts only on her register, which is traced out, so it does
  not change the protocol's channel and is omitted).
* A single finite Kraus index type `κ` serves every instrument (pad with zero operators).
* The protocol's channel is the sum over transcripts and Kraus indices of the branch operators,
  with Alice's register and Bob's leftover system traced out.

Back-assisted protocols (Definition 10) are the protocols whose forward message alphabet has at most
one element (`Subsingleton F`): the forward messages carry no information.
-/

open Matrix

namespace LeungSmithContinuity

/-- An `n`-use protocol for a channel `A' → B` with two-way classical communication, transmitting
the `K`-dimensional system `C_n` (see the module docstring for the encoding). -/
structure Protocol (A' B : Type) [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (K n : ℕ) where
  /-- Alice's auxiliary system. -/
  Ma : Type
  /-- Bob's auxiliary system. -/
  Mb : Type
  /-- Forward (Alice → Bob) message alphabet. -/
  F : Type
  /-- Backward (Bob → Alice) message alphabet. -/
  G : Type
  /-- Kraus index of the instruments. -/
  κ : Type
  [instFintypeMa : Fintype Ma]
  [instDecEqMa : DecidableEq Ma]
  [instFintypeMb : Fintype Mb]
  [instDecEqMb : DecidableEq Mb]
  [instFintypeF : Fintype F]
  [instDecEqF : DecidableEq F]
  [instFintypeG : Fintype G]
  [instDecEqG : DecidableEq G]
  [instFintypeκ : Fintype κ]
  /-- Initial basis state of Alice's auxiliary system. -/
  a0 : Ma
  /-- Initial basis state of Bob's auxiliary system. -/
  b0 : Mb
  /-- Alice's instrument in round `i` given the history `h`: Kraus operators `A_{i,h,f,k}`
  (outcome `f` = forward message) from her register `C_n M_a` to `C_n M_a ⊗ A'`. -/
  alice : Fin n → (Fin n → Option (F × G)) → F → κ → Matrix ((Fin K × Ma) × A') (Fin K × Ma) ℂ
  alice_complete : ∀ i h, ∑ f, ∑ k, (alice i h f k)ᴴ * alice i h f k = 1
  /-- Bob's instrument in round `i` given the history `h` and the current forward message `f`:
  Kraus operators `B_{i,h,f,g,k}` (outcome `g` = backward message) from `M_b ⊗ B` to `M_b`. -/
  bob : Fin n → (Fin n → Option (F × G)) → F → G → κ → Matrix Mb (Mb × B) ℂ
  bob_complete : ∀ i h f, ∑ g, ∑ k, (bob i h f g k)ᴴ * bob i h f g k = 1
  /-- Bob's final decoding channel `M_b → C_n`, given the whole transcript. -/
  dec : (Fin n → F × G) → κ → Matrix (Fin K) Mb ℂ
  dec_complete : ∀ τ, ∑ k, (dec τ k)ᴴ * dec τ k = 1

attribute [instance] Protocol.instFintypeMa Protocol.instDecEqMa Protocol.instFintypeMb
  Protocol.instDecEqMb Protocol.instFintypeF Protocol.instDecEqF Protocol.instFintypeG
  Protocol.instDecEqG Protocol.instFintypeκ

namespace Protocol

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B] {K n : ℕ}

/-- The history known before round `i`: the transcript entries `τ j` with `j < i`, the later ones
replaced by `none`. -/
def history (P : Protocol A' B K n) (i : Fin n) (τ : Fin n → P.F × P.G) :
    Fin n → Option (P.F × P.G) :=
  fun j => if j < i then some (τ j) else none

/-- The operator of round `i` on Alice's register ⊗ Bob's register along the transcript `τ`, for
Alice's Kraus index `ka`, the channel's Kraus index `kn` and Bob's Kraus index `kb`:
`(r, m) ← (r', m')` with entry `∑_{a', b} B_{m,(m',b)} K^N_{b,a'} A_{(r,a'),r'}`. -/
def roundOp (P : Protocol A' B K n) (N : WildeQIT.QChannel A' B) (i : Fin n)
    (τ : Fin n → P.F × P.G) (ka : P.κ) (kn : N.ι) (kb : P.κ) :
    Matrix ((Fin K × P.Ma) × P.Mb) ((Fin K × P.Ma) × P.Mb) ℂ :=
  Matrix.of fun x y =>
    ∑ a' : A', ∑ b : B,
      P.bob i (P.history i τ) (τ i).1 (τ i).2 kb x.2 (y.2, b) * N.K kn b a' *
        P.alice i (P.history i τ) (τ i).1 ka (x.1, a') y.1

/-- The initial embedding `C_n → (C_n ⊗ M_a) ⊗ M_b`, `|c⟩ ↦ |c, a₀⟩|b₀⟩`. -/
def initOp (P : Protocol A' B K n) : Matrix ((Fin K × P.Ma) × P.Mb) (Fin K) ℂ :=
  Matrix.of fun x c => if x = ((c, P.a0), P.b0) then 1 else 0

/-- The branch operator `C_n → (C_n ⊗ M_a) ⊗ C_n` of the transcript `τ` and the Kraus indices
`ks i = (Alice's, the channel's, Bob's)` of each round and `kd` of the decoding: all rounds in
order, then Bob's decoding `M_b → C_n`. The first factor `C_n ⊗ M_a` is Alice's register. -/
def branchOp (P : Protocol A' B K n) (N : WildeQIT.QChannel A' B) (τ : Fin n → P.F × P.G)
    (ks : Fin n → P.κ × N.ι × P.κ) (kd : P.κ) : Matrix ((Fin K × P.Ma) × Fin K) (Fin K) ℂ :=
  let V : Matrix ((Fin K × P.Ma) × P.Mb) (Fin K) ℂ :=
    ((List.finRange n).reverse.map fun i => P.roundOp N i τ (ks i).1 (ks i).2.1 (ks i).2.2).prod *
      P.initOp
  Matrix.of fun x c => ∑ m : P.Mb, P.dec τ kd x.2 m * V (x.1, m) c

/-- The protocol's channel tensored with the identity of a reference system `R`:
`(P_n ⊗ I_R)(X) = ∑_{τ, ks, kd} Tr_{Alice} (W ⊗ I_R) X (W ⊗ I_R)†`, `W = branchOp τ ks kd`, on
operators of `C_n ⊗ R`. -/
def applyRef (P : Protocol A' B K n) (N : WildeQIT.QChannel A' B) (R : Type) [Fintype R]
    (X : Matrix (Fin K × R) (Fin K × R) ℂ) : Matrix (Fin K × R) (Fin K × R) ℂ :=
  Matrix.of fun x y =>
    ∑ τ : Fin n → P.F × P.G, ∑ ks : Fin n → P.κ × N.ι × P.κ, ∑ kd : P.κ,
      ∑ r : Fin K × P.Ma, ∑ c₁ : Fin K, ∑ c₂ : Fin K,
        P.branchOp N τ ks kd (r, x.1) c₁ * X (c₁, x.2) (c₂, y.2) *
          star (P.branchOp N τ ks kd (r, y.1) c₂)

/-- Definition 9's accuracy requirement: for every finite reference system `R` and every state `ψ`
on `C_n ⊗ R`, `‖(P_n ⊗ I_R)(ψ) − ψ‖₁ ≤ ε`. -/
def IsAccurate (P : Protocol A' B K n) (N : WildeQIT.QChannel A' B) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (ψ : Matrix (Fin K × R) (Fin K × R) ℂ),
    WildeQIT.IsDensityOperator ψ → WildeQIT.traceNorm (P.applyRef N R ψ - ψ) ≤ ε

/-- Definition 10: a back-assisted protocol, i.e. one without forward classical communication (the
forward alphabet has at most one letter). -/
def IsBackOnly (P : Protocol A' B K n) : Prop := Subsingleton P.F

end Protocol

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

/-- Definition 9: `R` is achievable with two-way classical assistance. -/
def IsTwoWayAchievable (N : WildeQIT.QChannel A' B) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ nε : ℕ, ∀ n ≥ nε, ∃ K : ℕ, 0 < K ∧ (n : ℝ) * R ≤ Real.logb 2 K ∧
    ∃ P : Protocol A' B K n, P.IsAccurate N ε

/-- Definition 9: the quantum capacity with two-way classical assistance, `Q₂(N)`. -/
noncomputable def twoWayCapacity (N : WildeQIT.QChannel A' B) : ℝ :=
  sSup {R : ℝ | IsTwoWayAchievable N R}

/-- Definition 10: `R` is achievable with back classical assistance. -/
def IsBackAchievable (N : WildeQIT.QChannel A' B) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ nε : ℕ, ∀ n ≥ nε, ∃ K : ℕ, 0 < K ∧ (n : ℝ) * R ≤ Real.logb 2 K ∧
    ∃ P : Protocol A' B K n, P.IsBackOnly ∧ P.IsAccurate N ε

/-- Definition 10: the quantum capacity with back classical assistance, `Q_B(N)`. -/
noncomputable def backCapacity (N : WildeQIT.QChannel A' B) : ℝ :=
  sSup {R : ℝ | IsBackAchievable N R}

end LeungSmithContinuity


