-- Prove2me | Definitions.hex_5e.hex_99.Def_EisertEntQIT_NonlocalGates_Protocol
-- name    : EisertEntQIT_NonlocalGates_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:05:36.143918+00:00
-- url     : https://prove2.me/theorems/5e9986fb-f7ad-56b5-b0da-7be5fa47d769
-- title:
--   LOCC protocols as sequences of local operations and one-bit messages, with the classical communication counted per direction
-- statement:
--   Finitely many parties $\iota$ each hold a local system $\mathbb C^L$; the joint system is $\bigotimes_p\mathbb C^L$. A quantum operation is $\rho\mapsto\sum_iK_i\rho K_i^\dagger$ with $\sum_iK_i^\dagger K_i=\mathbb 1$ (Eqs. (1.13)–(1.14)). A **protocol** is a finite sequence of steps, applied in order:
--
--   * a **local operation** of a party $p$: a trace-preserving operation with Kraus operators $A_i$ on $p$'s system, acting as $A_i\otimes\mathbb 1$ (Eq. (1.20));
--   * a **one-bit message** from $p$ to $q\neq p$: $p$ applies a two-outcome instrument $\{A_{j,i}\}$ ($\sum_{j,i}A_{j,i}^\dagger A_{j,i}=\mathbb 1$), sends the outcome bit $j$, and $q$ applies a trace-preserving operation $\{B_{j,k}\}_k$ chosen by $j$; the step has Kraus operators $(A_{j,i})_p(B_{j,k})_q$.
--
--   The LOCC operation $E$ of the protocol is the composition of its steps. It sends $\mathrm{bits}(p\to q)$ bits from $p$ to $q$ (the number of its messages from $p$ to $q$) and $\mathrm{totalBits}$ bits in all.
--
--   **Formalization Note** The thesis defines LOCC as "any sequence of local operations and transmission of classical data about measurement outcomes" (p. 14) and measures non-locality by "the amount of necessary classical communication" (p. 77) without a formal round model. This definition makes the count explicit: a $b$-bit message is $b$ one-bit messages, and parties keep the outcomes they learn in local registers of $\mathbb C^L$, so later operations may depend on them. Every step is a trace-preserving LOCC operation, and every finite-round LOCC protocol with bit-string messages has this form. The published LOCC model `QAlgorithms_Papers_Independent_Dependency50_P22` (Chitambar et al.) uses broadcast rounds without a per-direction bit count, so it is not reused.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, §1, Eqs. (1.13), (1.14), (1.20), pp. 11–14; §4.1, p. 77

import Mathlib

open Matrix

namespace EisertEntQIT.NonlocalGates

/-!
# LOCC protocols with counted classical communication

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, §1 (local
operations and LOCC, pp. 13–14, Eqs. (1.13), (1.14), (1.20)) and §4.1 (p. 77: resources are
shared entanglement and the amount of classical communication).

The parties are a finite type `ι`; every party holds a local system `ℂ^L` (the same finite basis
type `L` for every party). The joint system is `⊗_p ℂ^L`, with basis states `x : ι → L`.
Operators are complex matrices on it; a quantum operation is given by Kraus operators,
`ρ ↦ Σ_i K_i ρ K_i†` with `Σ_i K_i† K_i = 1` (trace preserving, Eqs. (1.13)–(1.14)).

A protocol is a finite list of steps, applied in order:

* a **local operation** of one party `p`: a trace-preserving operation with Kraus operators
  `A_i` on `ℂ^L`, acting as `A_i ⊗ 1` on the joint system (Eq. (1.20));
* a **one-bit message** from `p` to `q ≠ p`: `p` applies a two-outcome instrument
  `{A_{j,i}}` (`Σ_{j,i} A_{j,i}† A_{j,i} = 1`), sends the outcome bit `j` to `q`, and `q` applies a
  trace-preserving operation `{B_{j,k}}_k` chosen by `j`. Its Kraus operators are
  `A_{j,i} ⊗ B_{j,k}`. A party keeps a record of outcomes and messages in its own local
  system (by writing them into local registers), so later local operations may depend on them.

Every step is a trace-preserving LOCC operation, and every finite-round LOCC protocol whose
classical messages are bit strings is a protocol of this form (a `b`-bit message is `b`
consecutive one-bit messages). The classical communication of a protocol is counted by its
message steps: `bitsFromTo P p q` bits from `p` to `q`, `totalBits P` bits in all.
-/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Type} [Fintype L] [DecidableEq L]

/-- The operator `X` acting on party `p`'s local system and as the identity on every other
party, `X_p ⊗ 1`, on the joint system `⊗_q ℂ^L` (basis states `x : ι → L`). -/
def localEmbed (p : ι) (X : Matrix L L ℂ) : Matrix (ι → L) (ι → L) ℂ :=
  fun x y => if ∀ q, q ≠ p → x q = y q then X (x p) (y p) else 0

/-- A trace-preserving local operation of party `party`, with Kraus operators
`kraus 0, …, kraus (r − 1)` on its local system (Eq. (1.20), `Σ_i A_i† A_i = 1`). -/
structure LocalOp (ι L : Type) [Fintype L] [DecidableEq L] where
  /-- The acting party. -/
  party : ι
  /-- Number of Kraus operators. -/
  r : ℕ
  /-- The Kraus operators on the party's local system. -/
  kraus : Fin r → Matrix L L ℂ
  /-- Trace preservation. -/
  tp : ∑ i, (kraus i)ᴴ * kraus i = 1

/-- One bit of classical communication from `sender` to `receiver`: the sender applies the
two-outcome instrument `instr` (outcome `j : Fin 2`, Kraus operators `instr j i`, jointly trace
preserving), sends `j`, and the receiver applies the trace-preserving operation `recv j`. -/
structure Message (ι L : Type) [Fintype L] [DecidableEq L] where
  /-- The party sending the bit. -/
  sender : ι
  /-- The party receiving the bit. -/
  receiver : ι
  /-- Communication is between two different parties. -/
  sender_ne_receiver : sender ≠ receiver
  /-- Number of Kraus operators per outcome of the sender's instrument. -/
  r : ℕ
  /-- The sender's instrument: Kraus operators `instr j i` of outcome `j`. -/
  instr : Fin 2 → Fin r → Matrix L L ℂ
  /-- The instrument is trace preserving. -/
  instr_tp : ∑ j, ∑ i, (instr j i)ᴴ * instr j i = 1
  /-- Number of Kraus operators of the receiver's operations. -/
  s : ℕ
  /-- The receiver's operation after receiving the bit `j`. -/
  recv : Fin 2 → Fin s → Matrix L L ℂ
  /-- Each of the receiver's operations is trace preserving. -/
  recv_tp : ∀ j, ∑ k, (recv j k)ᴴ * recv j k = 1

/-- A protocol step: a local operation, or a one-bit message. -/
inductive Step (ι L : Type) [Fintype L] [DecidableEq L] where
  /-- A local operation of one party. -/
  | loc : LocalOp ι L → Step ι L
  /-- One bit of classical communication between two parties. -/
  | msg : Message ι L → Step ι L

/-- An LOCC protocol: a finite sequence of steps, performed in list order. -/
abbrev Protocol (ι L : Type) [Fintype L] [DecidableEq L] := List (Step ι L)

/-- The action `ρ ↦ Σ_i (A_i ⊗ 1) ρ (A_i ⊗ 1)†` of a local operation on the joint system. -/
def LocalOp.apply (o : LocalOp ι L) (ρ : Matrix (ι → L) (ι → L) ℂ) :
    Matrix (ι → L) (ι → L) ℂ :=
  ∑ i, localEmbed o.party (o.kraus i) * ρ * (localEmbed o.party (o.kraus i))ᴴ

/-- The action of a one-bit message on the joint system: Kraus operators
`(A_{j,i})_sender (B_{j,k})_receiver` over `j : Fin 2` and all `i, k`. -/
def Message.apply (m : Message ι L) (ρ : Matrix (ι → L) (ι → L) ℂ) :
    Matrix (ι → L) (ι → L) ℂ :=
  ∑ j, ∑ i, ∑ k,
    (localEmbed m.sender (m.instr j i) * localEmbed m.receiver (m.recv j k)) * ρ *
      (localEmbed m.sender (m.instr j i) * localEmbed m.receiver (m.recv j k))ᴴ

/-- The action of one step on the joint system. -/
def Step.apply : Step ι L → Matrix (ι → L) (ι → L) ℂ → Matrix (ι → L) (ι → L) ℂ
  | .loc o, ρ => o.apply ρ
  | .msg m, ρ => m.apply ρ

/-- The trace-preserving LOCC operation `E` of a protocol: its steps applied in order. -/
def run (P : Protocol ι L) (ρ : Matrix (ι → L) (ι → L) ℂ) : Matrix (ι → L) (ι → L) ℂ :=
  P.foldl (fun σ s => s.apply σ) ρ

/-- Bits a single step sends from `p` to `q`: `1` for a message from `p` to `q`, else `0`. -/
def Step.bitsFromTo (p q : ι) : Step ι L → ℕ
  | .loc _ => 0
  | .msg m => if m.sender = p ∧ m.receiver = q then 1 else 0

/-- Bits a single step sends: `1` for a message, `0` for a local operation. -/
def Step.bits : Step ι L → ℕ
  | .loc _ => 0
  | .msg _ => 1

/-- The number of bits of classical communication the protocol sends from party `p` to
party `q`. -/
def bitsFromTo (P : Protocol ι L) (p q : ι) : ℕ :=
  (P.map (Step.bitsFromTo p q)).sum

/-- The total number of bits of classical communication of the protocol. -/
def totalBits (P : Protocol ι L) : ℕ :=
  (P.map Step.bits).sum

end EisertEntQIT.NonlocalGates


