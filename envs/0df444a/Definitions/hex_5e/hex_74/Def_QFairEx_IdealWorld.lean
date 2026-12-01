-- Prove2me | Definitions.hex_5e.hex_74.Def_QFairEx_IdealWorld
-- name    : QFairEx_IdealWorld
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T19:13:22.610893+00:00
-- url     : https://prove2.me/theorems/5e7469ec-d5f8-53d0-9d58-5e467a7a255c
-- title:
--   The ideal world of quantum fair exchange (Figure 5.1), simulators, the simulation error (5.3) and perfect correctness
-- statement:
--   **Verification** (§5.1). $\mathsf{Ver}_b$ performs the measurement $\{\Pi_b,I-\Pi_b\}$ on a register of $n_b$ qubits and returns its outcome with the post-measurement state. A `VerifierPair` is the pair of projectors $(\Pi_0,\Pi_1)$.
--
--   **Ideal world (Figure 5.1)**, honest party $P_h$:
--   1. $P_h$ sends $I_h$ to $F_{FE}$, which applies $\mathsf{Ver}_h$, records $f_h$ and retains $J_h$.
--   2. The simulator sends either `abort` or a register $J_{1-h}$. On `abort`, $F_{FE}$ sends $(\mathrm{rej},J_h)$ to $P_h$ and nothing to the simulator.
--   3. $F_{FE}$ applies $\mathsf{Ver}_{1-h}$ to $J_{1-h}$.
--   4. If $f_h=f_{1-h}=\mathrm{acc}$, it sends $(\mathrm{acc},J_{1-h})$ to $P_h$ and $(\mathrm{acc},J_h)$ to the simulator; otherwise $(\mathrm{rej},J_h)$ to $P_h$ and $(\mathrm{rej},J_{1-h})$ to the simulator.
--
--   **A simulator** (`Simulator1` for corrupted $P_1$, `Simulator0` for corrupted $P_0$) receives $I_{1-h}E$. Its first operation is an instrument with two branches: `abort` (keeping a memory $S$) and `submit` (a register $J_{1-h}$ and a memory $S$). Its final operation maps its memory, with the register received from $F_{FE}$ if any, to the output register $O_A$: `finAbort`, `finAcc`, `finRej`. `IsValid` asks that these be quantum operations (completely positive; `abort` and `submit` together, and each final map, trace preserving).
--
--   `idealAcc0`, `idealRej0` (and `idealAcc1`, `idealRej1`) are the two blocks $d_h=\mathrm{acc}$, $d_h=\mathrm{rej}$ of $\mathrm{IDEAL}^h_{\mathsf{Sim}}(\rho)$, the joint state of $O_h$ and $O_A$.
--
--   **Simulation error** (`simError0`, `simError1`): $\tfrac12\big\|\mathrm{REAL}^h_{\Pi,A}(\rho)-\mathrm{IDEAL}^h_{\mathsf{Sim}}(\rho)\big\|_1$ of (5.3). Both states are block diagonal in the decision $d_h$, so the trace norm is the sum over the two decisions.
--
--   **Perfect correctness** (`StorageProtocol.PerfectlyCorrect`): the correctness clause of Definition 5.2 with $\varepsilon=0$. For every $\rho_{I_0I_1E}$, with $p_{acc}$ the probability that both verifications accept: in the honest execution both parties accept with probability at least $p_{acc}$, and conditioned on acceptance the joint state of the two outputs and $E$ equals the residual state $(\Pi_0\otimes\Pi_1\otimes I)\rho(\Pi_0\otimes\Pi_1\otimes I)/p_{acc}$ with $P_0$ holding the residual of $I_1$ and $P_1$ that of $I_0$. (The equality of conditional states is written without dividing by the probabilities.)
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), §5.1 p.30 (projective verification), §5.2 p.31 (ideal world), Figure 5.1 p.32, Definition 5.2 pp.31–32, equation (5.3)

import Mathlib
import Definitions.hex_51.hex_47.Def_QFairEx_StorageModel

set_option autoImplicit false

noncomputable section

namespace QFairEx

open InvariantMoneySecurity.Decomposition (Bits)
open scoped ComplexOrder

/-!
# The ideal world of quantum fair exchange and simulation security

Chung, Lee, Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of
2026-11-02, sha256 0099b883…), §5.1 (p.30: projective verification), §5.2 (p.31: ideal world),
Figure 5.1 (p.32) and Definition 5.2 (pp.31–32).
-/

/-- A linear map on the operators of a register `A`, applied to the `A` part of an operator on
`R × A` (the identity on `R`). -/
def onRight {R A B : Type}
    (Φ : Matrix A A ℂ → Matrix B B ℂ) (X : Matrix (R × A) (R × A) ℂ) : Matrix (R × B) (R × B) ℂ :=
  fun u u' => Φ (fun a a' => X (u.1, a) (u'.1, a')) u.2 u'.2

/-- `(Π ⊗ 1) X (Π ⊗ 1)` for an operator `X` on `R × A` and `Π` on `R`. -/
def projLeft {R A : Type} [Fintype R] (Pr : Matrix R R ℂ) (X : Matrix (R × A) (R × A) ℂ) :
    Matrix (R × A) (R × A) ℂ :=
  fun u u' => ∑ k : R, ∑ l : R, Pr u.1 k * X (k, u.2) (l, u'.2) * Pr l u'.1

/-- `(1 ⊗ Π ⊗ 1) X (1 ⊗ Π ⊗ 1)` for an operator `X` on `R × (J × A)` and `Π` on `J`. -/
def projMid {R J A : Type} [Fintype J] (Pr : Matrix J J ℂ)
    (X : Matrix (R × J × A) (R × J × A) ℂ) : Matrix (R × J × A) (R × J × A) ℂ :=
  fun u u' => ∑ k : J, ∑ l : J, Pr u.2.1 k * X (u.1, k, u.2.2) (u'.1, l, u'.2.2) * Pr l u'.2.1

/-- Exchanging the first two registers of an operator on `R × J × A`. -/
def swap12 {R J A : Type} (X : Matrix (R × J × A) (R × J × A) ℂ) :
    Matrix (J × R × A) (J × R × A) ℂ :=
  fun u u' => X (u.2.1, u.1, u.2.2) (u'.2.1, u'.1, u'.2.2)

/-- **A pair of projective verification procedures** (§5.1): `Ver_b` performs the measurement
`{Π_b, I − Π_b}` on a register of `n_b` qubits and returns its outcome with the post-measurement
state. -/
structure VerifierPair (n0 n1 : ℕ) where
  proj0 : Matrix (Bits n0) (Bits n0) ℂ
  proj1 : Matrix (Bits n1) (Bits n1) ℂ

/-- The projectors are orthogonal projectors. -/
def VerifierPair.IsValid {n0 n1 : ℕ} (V : VerifierPair n0 n1) : Prop :=
  V.proj0.conjTranspose = V.proj0 ∧ V.proj0 * V.proj0 = V.proj0 ∧
  V.proj1.conjTranspose = V.proj1 ∧ V.proj1 * V.proj1 = V.proj1

/-- **A simulator for a corrupted `P₁`** (ideal world, §5.2 and Figure 5.1). It receives
`I₁ E`. Its first operation either sends `abort` to the functionality, keeping a memory `S`, or
submits a register `J₁` of `n1` qubits, keeping `S` (the two branches `abort`, `submit` of one
instrument). Its final operation maps its memory, together with the register received from the
functionality if any, to the output register `O_A` (here `ε`):
* `finAbort` after `abort` (the functionality sends it no output);
* `finAcc` after receiving `(acc, J₀)`;
* `finRej` after receiving `(rej, J₁)`. -/
structure Simulator1 (n0 n1 : ℕ) (ε : Type) where
  S : Type
  [fintypeS : Fintype S]
  [decEqS : DecidableEq S]
  abort : Matrix (Bits n1 × ε) (Bits n1 × ε) ℂ → Matrix S S ℂ
  submit : Matrix (Bits n1 × ε) (Bits n1 × ε) ℂ → Matrix (Bits n1 × S) (Bits n1 × S) ℂ
  finAbort : Matrix S S ℂ → Matrix ε ε ℂ
  finAcc : Matrix (Bits n0 × S) (Bits n0 × S) ℂ → Matrix ε ε ℂ
  finRej : Matrix (Bits n1 × S) (Bits n1 × S) ℂ → Matrix ε ε ℂ

attribute [instance] Simulator1.fintypeS Simulator1.decEqS

/-- A simulator for a corrupted `P₀`: the same with the roles exchanged (it receives `I₀ E`,
submits `J₀`, and receives `(acc, J₁)` or `(rej, J₀)`). -/
structure Simulator0 (n0 n1 : ℕ) (ε : Type) where
  S : Type
  [fintypeS : Fintype S]
  [decEqS : DecidableEq S]
  abort : Matrix (Bits n0 × ε) (Bits n0 × ε) ℂ → Matrix S S ℂ
  submit : Matrix (Bits n0 × ε) (Bits n0 × ε) ℂ → Matrix (Bits n0 × S) (Bits n0 × S) ℂ
  finAbort : Matrix S S ℂ → Matrix ε ε ℂ
  finAcc : Matrix (Bits n1 × S) (Bits n1 × S) ℂ → Matrix ε ε ℂ
  finRej : Matrix (Bits n0 × S) (Bits n0 × S) ℂ → Matrix ε ε ℂ

attribute [instance] Simulator0.fintypeS Simulator0.decEqS

/-- The simulator's operations are quantum operations: all five maps are completely positive,
`abort` and `submit` together preserve the trace, and each final map preserves the trace. -/
def Simulator1.IsValid {n0 n1 : ℕ} {ε : Type} [Fintype ε] (Sim : Simulator1 n0 n1 ε) : Prop :=
  IsCPMap Sim.abort ∧ IsCPMap Sim.submit ∧ IsCPMap Sim.finAbort ∧ IsCPMap Sim.finAcc ∧
  IsCPMap Sim.finRej ∧
  (∀ X, (Sim.abort X).trace + (Sim.submit X).trace = X.trace) ∧
  (∀ X, (Sim.finAbort X).trace = X.trace) ∧ (∀ X, (Sim.finAcc X).trace = X.trace) ∧
  (∀ X, (Sim.finRej X).trace = X.trace)

/-- The same for a simulator for a corrupted `P₀`. -/
def Simulator0.IsValid {n0 n1 : ℕ} {ε : Type} [Fintype ε] (Sim : Simulator0 n0 n1 ε) : Prop :=
  IsCPMap Sim.abort ∧ IsCPMap Sim.submit ∧ IsCPMap Sim.finAbort ∧ IsCPMap Sim.finAcc ∧
  IsCPMap Sim.finRej ∧
  (∀ X, (Sim.abort X).trace + (Sim.submit X).trace = X.trace) ∧
  (∀ X, (Sim.finAbort X).trace = X.trace) ∧ (∀ X, (Sim.finAcc X).trace = X.trace) ∧
  (∀ X, (Sim.finRej X).trace = X.trace)

namespace VerifierPair

variable {n0 n1 : ℕ} (V : VerifierPair n0 n1) {ε : Type}

/-! ### The ideal execution with an honest `P₀` (Figure 5.1 with `h = 0`) -/

/-- Step 1: the functionality applies `Ver₀` to `I₀`; the branch with outcome `f₀`
(`true` is `acc`), as an operator on `J₀ × (I₁ × E)`. -/
def ideal0Ver (f0 : Bool) (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ :=
  projLeft (if f0 then V.proj0 else 1 - V.proj0) ρ

/-- Steps 2–3 on the branch where the simulator submits `J₁`: the functionality applies `Ver₁`
to `J₁`; the branch with outcomes `(f₀, f₁)`, an operator on `J₀ × (J₁ × S)`. -/
def ideal0Sub (Sim : Simulator1 n0 n1 ε) (f0 f1 : Bool)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n0 × Bits n1 × Sim.S) (Bits n0 × Bits n1 × Sim.S) ℂ :=
  projMid (if f1 then V.proj1 else 1 - V.proj1) (onRight Sim.submit (V.ideal0Ver f0 ρ))

/-- `IDEAL⁰` on the branch where `P₀` outputs `acc`: both verifications accept, `P₀` receives
`J₁` and the simulator receives `(acc, J₀)`. The joint operator of `P₀`'s output (`n1` qubits)
and the simulator's output. -/
def idealAcc0 (Sim : Simulator1 n0 n1 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n1 × ε) (Bits n1 × ε) ℂ :=
  onRight Sim.finAcc (swap12 (V.ideal0Sub Sim true true ρ))

/-- `IDEAL⁰` on the branch where `P₀` outputs `rej`: either the simulator sends `abort` (then
`P₀` receives `(rej, J₀)` and the simulator nothing), or it submits `J₁` and at least one
verification rejects (then `P₀` receives `(rej, J₀)` and the simulator `(rej, J₁)`). The joint
operator of `P₀`'s output (`n0` qubits) and the simulator's output. -/
def idealRej0 (Sim : Simulator1 n0 n1 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n0 × ε) (Bits n0 × ε) ℂ :=
  onRight Sim.finAbort (onRight Sim.abort (V.ideal0Ver true ρ + V.ideal0Ver false ρ)) +
  onRight Sim.finRej (V.ideal0Sub Sim true false ρ + V.ideal0Sub Sim false true ρ +
    V.ideal0Sub Sim false false ρ)

/-! ### The ideal execution with an honest `P₁` (Figure 5.1 with `h = 1`) -/

/-- The input operator with the two input registers exchanged: `I₁ × (I₀ × E)`. -/
def ideal1Ver (f1 : Bool) (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n1 × Bits n0 × ε) (Bits n1 × Bits n0 × ε) ℂ :=
  projLeft (if f1 then V.proj1 else 1 - V.proj1) (swap12 ρ)

/-- The branch with outcomes `(f₁, f₀)` when the simulator submits `J₀`: an operator on
`J₁ × (J₀ × S)`. -/
def ideal1Sub (Sim : Simulator0 n0 n1 ε) (f1 f0 : Bool)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n1 × Bits n0 × Sim.S) (Bits n1 × Bits n0 × Sim.S) ℂ :=
  projMid (if f0 then V.proj0 else 1 - V.proj0) (onRight Sim.submit (V.ideal1Ver f1 ρ))

/-- `IDEAL¹` on the branch where `P₁` outputs `acc` (`n0` output qubits). -/
def idealAcc1 (Sim : Simulator0 n0 n1 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n0 × ε) (Bits n0 × ε) ℂ :=
  onRight Sim.finAcc (swap12 (V.ideal1Sub Sim true true ρ))

/-- `IDEAL¹` on the branch where `P₁` outputs `rej` (`n1` output qubits). -/
def idealRej1 (Sim : Simulator0 n0 n1 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) :
    Matrix (Bits n1 × ε) (Bits n1 × ε) ℂ :=
  onRight Sim.finAbort (onRight Sim.abort (V.ideal1Ver true ρ + V.ideal1Ver false ρ)) +
  onRight Sim.finRej (V.ideal1Sub Sim true false ρ + V.ideal1Sub Sim false true ρ +
    V.ideal1Sub Sim false false ρ)

end VerifierPair

/-- A density operator: positive semidefinite with trace one. -/
def IsDensityOp {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- **Perfect correctness** (Definition 5.2, the correctness clause with `ε = 0`): "for every
initial joint state `ρ_{I₀I₁E}`, the following holds when all parties follow `Π`. Let `p_acc` be
the probability that applying `Ver₀` to `I₀` and `Ver₁` to `I₁` yields `acc` for both. Then both
parties accept with probability at least `p_acc`. Conditioned on acceptance, the joint state of
the two quantum outputs and `E` equals the residual state of `Ver₀ ⊗ Ver₁` applied to
`ρ_{I₀I₁E}`, post-selected on both verifications accepting, with `P₀` holding the residual of
`I₁` and `P₁` holding the residual of `I₀`."

`res` is the subnormalized residual `(Π₀ ⊗ Π₁ ⊗ 1) ρ (Π₀ ⊗ Π₁ ⊗ 1)` with the two registers
exchanged, of trace `p_acc`; `acc` is the subnormalized state of the honest execution on the
branch where both parties accept. The equality of the two conditional states is written without
dividing by the probabilities. -/
def StorageProtocol.PerfectlyCorrect {n0 n1 : ℕ} (P : StorageProtocol n0 n1)
    (V : VerifierPair n0 n1) : Prop :=
  ∀ (ε : Type) [Fintype ε] (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ),
    IsDensityOp ρ →
      (swap12 (projLeft V.proj0 (projMid V.proj1 ρ))).trace.re ≤ (P.honestAccAcc ρ).trace.re ∧
      (swap12 (projLeft V.proj0 (projMid V.proj1 ρ))).trace • P.honestAccAcc ρ =
        (P.honestAccAcc ρ).trace • swap12 (projLeft V.proj0 (projMid V.proj1 ρ))

/-- **The simulation error** `½‖REAL⁰_{Π,A}(ρ) − IDEAL⁰_{Sim}(ρ)‖₁` of (5.3) for an honest `P₀`:
the two joint states on `O₀ O_A` are block diagonal in the decision `d₀`, so the trace norm of
their difference is the sum over the two decisions. -/
def simError0 {n0 n1 : ℕ} {ε : Type} [Fintype ε] [DecidableEq ε] (P : StorageProtocol n0 n1)
    (V : VerifierPair n0 n1) (A : P.Adversary1 ε) (Sim : Simulator1 n0 n1 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) : ℝ :=
  (WildeQIT.traceNorm (P.realAcc0 A ρ - V.idealAcc0 Sim ρ) +
    WildeQIT.traceNorm (P.realRej0 A ρ - V.idealRej0 Sim ρ)) / 2

/-- The simulation error for an honest `P₁`. -/
def simError1 {n0 n1 : ℕ} {ε : Type} [Fintype ε] [DecidableEq ε] (P : StorageProtocol n0 n1)
    (V : VerifierPair n0 n1) (A : P.Adversary0 ε) (Sim : Simulator0 n0 n1 ε)
    (ρ : Matrix (Bits n0 × Bits n1 × ε) (Bits n0 × Bits n1 × ε) ℂ) : ℝ :=
  (WildeQIT.traceNorm (P.realAcc1 A ρ - V.idealAcc1 Sim ρ) +
    WildeQIT.traceNorm (P.realRej1 A ρ - V.idealRej1 Sim ρ)) / 2

end QFairEx


