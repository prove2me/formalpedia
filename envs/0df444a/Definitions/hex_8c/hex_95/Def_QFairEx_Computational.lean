-- Prove2me | Definitions.hex_8c.hex_95.Def_QFairEx_Computational
-- name    : QFairEx_Computational
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T16:39:27.471738+00:00
-- url     : https://prove2.me/theorems/8c9529d9-5974-50fc-adf0-40cf5f41e796
-- title:
--   Protocols of the computational setting: qpt exchange parties, ppt classical trusted party (§4.1)
-- statement:
--   **The computational setting of Section 4.1.** In the computational setting "the exchange parties and the auxiliary preparation algorithm are qpt, the purely classical trusted party is ppt"; the auxiliary preparation "receives only the public inputs and uses independent randomness".
--
--   A **protocol of the computational setting** (`CompProtocol n L`), for verifier inputs of $n(\kappa)$ qubits and public labels of $L(\kappa)$ bits, consists of
--
--   - register sizes for every $\kappa$ (work registers, quantum and classical messages, classical memories, the trusted party's state and coin counts);
--   - a public round bound $T(\kappa)$;
--   - uniform polynomial-time quantum circuit families for the auxiliary preparation (input: the two public labels; output: the three classical memories and the two work registers) and for each step of each exchange party in the alternating-round model of Definition 4.1 (message generation, processing after sending, processing a received message, processing an omitted message, final decision with its output state);
--   - three randomized string functions for the trusted party's steps (message generation, processing a message of $P_0$, processing a message of $P_1$), which read $1^\kappa$, the trusted party's classical state and the received message; an omitted message has its own code.
--
--   `CompProtocol.protocol F κ ℓ₀ ℓ₁` is the resulting protocol of the alternating-round model (the published `QFairEx.Protocol`) at security parameter $\kappa$ with public labels $(\ell_0,\ell_1)$. A classical input or output of a circuit is a prefix of wires holding a computational-basis string; each step is the cq-operation obtained by measuring the classical output prefix, and each kernel of the trusted party is the output law of its string function with uniform coins.
--
--   `CompProtocol.Efficient` collects the remaining conditions: $T(\kappa)\ge1$, $T$ and the coin counts are polynomially bounded, and the trusted party's three functions are polynomial-time computable.
--
--   **Formalization Note.**
--   - Efficient quantum algorithms are the published uniform circuit families `InvariantMoneySecurity.Decomposition.QPT`: circuits of gates on at most three qubits with clean ancillas and discarded wires, generated in polynomial time.
--   - A step does not take the round number or the labels as a separate input. A process keeps what it needs of them in its classical memory, which the auxiliary preparation initializes from the public labels; every protocol whose steps depend on the round or the labels is of this form.
--   - Classical alphabets are bit strings of fixed length for each $\kappa$.
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), §4.1, pp.18–20 (Definition 4.1 and the paragraph "Information-theoretic and computational settings")

import Mathlib
import Definitions.hex_53.hex_9b.Def_QFairEx_PerfectlySecure
import Definitions.hex_5e.hex_db.Def_QFairEx_Protocol_IsValid
import Definitions.hex_ee.hex_d3.Def_InvariantMoneySecurity_Decomposition_UniformCircuits

set_option autoImplicit false

noncomputable section

namespace QFairEx

open InvariantMoneySecurity.Decomposition

/-!
# The computational setting of Section 4.1, security against fail-stop adversaries, and
# unclonable states

Chung, Lee, Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of
2026-11-02, sha256 0099b883…), §4.1 (pp.18–20: the settings paragraph and Definition 4.3) and
§4.3 (pp.26–27: Definition 4.13 and the assumption of projective verification).

Registers are qubit registers `Bits m = Fin m → Bool`. Efficient quantum algorithms are the
published uniform circuit families `InvariantMoneySecurity.Decomposition.QPT` (circuits of local
gates with clean ancillas and discarded wires, generated in polynomial time); a classical input
or output of an algorithm is a prefix of wires that holds a computational-basis string.
-/

/-! ### Registers -/

/-- Two qubit registers as one: `Bits a × Bits b → Bits (a + b)`, first register first. -/
def joinBits {a b : ℕ} (x : Bits a × Bits b) : Bits (a + b) := appendBits x.1 x.2

/-- The first `a` wires of a register of `a + b` wires. -/
def leftBits {a b : ℕ} (x : Bits (a + b)) : Bits a := fun i => x (Fin.castAdd b i)

/-- The last `b` wires of a register of `a + b` wires. -/
def rightBits {a b : ℕ} (x : Bits (a + b)) : Bits b := fun i => x (Fin.natAdd a i)

/-- An operator on two registers, read as an operator on the joined register. -/
def joinM {a b : ℕ} (ρ : Matrix (Bits a × Bits b) (Bits a × Bits b) ℂ) :
    Matrix (Bits (a + b)) (Bits (a + b)) ℂ :=
  fun x y => ρ (leftBits x, rightBits x) (leftBits y, rightBits y)

/-- An operator on a joined register, read as an operator on the two registers. -/
def splitM {a b : ℕ} (σ : Matrix (Bits (a + b)) (Bits (a + b)) ℂ) :
    Matrix (Bits a × Bits b) (Bits a × Bits b) ℂ :=
  fun x y => σ (joinBits x) (joinBits y)

/-- An operator on three registers `(A × B) × C`, read as an operator on the joined register. -/
def joinM3 {a b c : ℕ}
    (ρ : Matrix ((Bits a × Bits b) × Bits c) ((Bits a × Bits b) × Bits c) ℂ) :
    Matrix (Bits ((a + b) + c)) (Bits ((a + b) + c)) ℂ :=
  fun x y => ρ ((leftBits (leftBits x), rightBits (leftBits x)), rightBits x)
    ((leftBits (leftBits y), rightBits (leftBits y)), rightBits y)

/-- An operator on a joined register of three parts, read as an operator on `(A × B) × C`. -/
def splitM3 {a b c : ℕ} (σ : Matrix (Bits ((a + b) + c)) (Bits ((a + b) + c)) ℂ) :
    Matrix ((Bits a × Bits b) × Bits c) ((Bits a × Bits b) × Bits c) ℂ :=
  fun x y => σ (appendBits (joinBits x.1) x.2) (appendBits (joinBits y.1) y.2)

/-- The block of an operator on `a + b` wires in which the first `a` wires hold the classical
string `y` on both sides: the (subnormalized) state of the last `b` wires when the first `a`
wires are measured in the computational basis with outcome `y`. -/
def cqBlock {a b : ℕ} (y : Bits a) (σ : Matrix (Bits (a + b)) (Bits (a + b)) ℂ) :
    Matrix (Bits b) (Bits b) ℂ :=
  fun u v => σ (appendBits y u) (appendBits y v)

/-- The cq-operation computed by a circuit with a classical input prefix of `a` wires, a quantum
input of `b` wires, a classical output prefix of `c` wires and a quantum output of `d` wires:
on classical input `x` and quantum input `ρ`, the branch with classical output `y`. The output
prefix is measured in the computational basis. -/
def circBranch {a b c d : ℕ} (C : Circuit (a + b) (c + d)) (x : Bits a) (y : Bits c)
    (ρ : Matrix (Bits b) (Bits b) ℂ) : Matrix (Bits d) (Bits d) ℂ :=
  cqBlock y (C.run (classicalQuantumInput x ρ))

/-- The cq-state prepared by a circuit with a classical input of `a` wires and no quantum input,
a classical output prefix of `c` wires and a quantum output of `d` wires: the branch with
classical output `y` on classical input `x`. -/
def circPrep {a c d : ℕ} (C : Circuit a (c + d)) (x : Bits a) (y : Bits c) :
    Matrix (Bits d) (Bits d) ℂ :=
  cqBlock y (C.run (ketbra (basisVector x)))

/-- The one-wire strings `acc` (`true`) and `rej` (`false`). -/
def flagBits (f : Bool) : Bits 1 := fun _ => f

/-! ### The classical trusted party as a probabilistic polynomial-time machine -/

/-- The probability that a randomized string function `f`, given `m` uniform coins after its
input `x`, outputs `y`. -/
def coinProb (f : List Bool → List Bool) (m : ℕ) (x y : List Bool) : ℝ :=
  ((Finset.univ.filter fun r : Bits m => f (x ++ List.ofFn r) = y).card : ℝ) / 2 ^ m

/-- The code of an optional message of `b` bits: `1` followed by the message, or `0` followed by
`b` zeros for an omitted message (`abort`). -/
def optCode {b : ℕ} : Option (Bits b) → List Bool
  | some x => true :: List.ofFn x
  | none => false :: List.replicate b false

/-! ### Protocols of the computational setting -/

/-- The register sizes of a protocol at one value of the security parameter: work registers
`w0, w1`, quantum messages `q0, q1`, classical memories `k0, k1`, the state `c` of the trusted
party, classical messages to the trusted party `b0, b1`, from it `a0, a1`, classical parts
`d0, d1` of the messages between the exchange parties, and the numbers of coins of the trusted
party's three steps. -/
structure Sizes where
  w0 : ℕ
  w1 : ℕ
  q0 : ℕ
  q1 : ℕ
  k0 : ℕ
  k1 : ℕ
  c : ℕ
  b0 : ℕ
  b1 : ℕ
  a0 : ℕ
  a1 : ℕ
  d0 : ℕ
  d1 : ℕ
  mGen : ℕ
  mRecv0 : ℕ
  mRecv1 : ℕ

/-- **A fair-exchange protocol of the computational setting** (§4.1, p.20: "In the computational
setting, the exchange parties and the auxiliary preparation algorithm are qpt, the purely
classical trusted party is ppt. … The auxiliary preparation algorithm receives only the public
inputs and uses independent randomness."), for verifier inputs of `n κ` qubits and public labels
of `L κ` bits.

* `aux`: the auxiliary preparation, a uniform circuit family that reads the public labels
  `(ℓ₀, ℓ₁)` and outputs the classical memories `(k₀, k₁, c)` of the three processes and the work
  registers `(W₀, W₁)`.
* `gen0`, `send0`, `recv0`, `abort0`, `out0` and the same for `P₁`: the steps of the exchange
  parties of Definition 4.1 (see `QFairEx.Protocol`), each a uniform circuit family acting on the
  party's classical memory, the classical messages it received, its register (input register
  then work register) and a received quantum message. `out0` outputs one decision wire (`acc` is
  `true`) and `n κ` output qubits.
* `fGen`, `fRecv0`, `fRecv1`: the trusted party's steps, randomized string functions reading
  `1^κ`, its state and the received message (an omitted message is coded by `optCode`).
* `T κ`: the public round bound.

**Formalization Note.** A step does not take the round number or the labels as a separate input:
a process keeps what it needs of them in its classical memory, which `aux` initializes from the
public labels. Every protocol whose steps depend on the round or on the labels is of this form. -/
structure CompProtocol (n L : ℕ → ℕ) where
  s : ℕ → Sizes
  T : ℕ → ℕ
  aux : QPT (fun κ => L κ + L κ)
    (fun κ => ((s κ).k0 + (s κ).k1 + (s κ).c) + ((s κ).w0 + (s κ).w1))
  gen0 : QPT (fun κ => (s κ).k0 + (n κ + (s κ).w0))
    (fun κ => ((s κ).k0 + (s κ).b0 + (s κ).d0) + ((n κ + (s κ).w0) + (s κ).q0))
  send0 : QPT (fun κ => ((s κ).k0 + (s κ).a0) + (n κ + (s κ).w0))
    (fun κ => (s κ).k0 + (n κ + (s κ).w0))
  recv0 : QPT (fun κ => ((s κ).k0 + (s κ).a0 + (s κ).d1) + ((n κ + (s κ).w0) + (s κ).q1))
    (fun κ => (s κ).k0 + (n κ + (s κ).w0))
  abort0 : QPT (fun κ => ((s κ).k0 + (s κ).a0) + (n κ + (s κ).w0))
    (fun κ => (s κ).k0 + (n κ + (s κ).w0))
  out0 : QPT (fun κ => (s κ).k0 + (n κ + (s κ).w0)) (fun κ => 1 + n κ)
  gen1 : QPT (fun κ => (s κ).k1 + (n κ + (s κ).w1))
    (fun κ => ((s κ).k1 + (s κ).b1 + (s κ).d1) + ((n κ + (s κ).w1) + (s κ).q1))
  send1 : QPT (fun κ => ((s κ).k1 + (s κ).a1) + (n κ + (s κ).w1))
    (fun κ => (s κ).k1 + (n κ + (s κ).w1))
  recv1 : QPT (fun κ => ((s κ).k1 + (s κ).a1 + (s κ).d0) + ((n κ + (s κ).w1) + (s κ).q0))
    (fun κ => (s κ).k1 + (n κ + (s κ).w1))
  abort1 : QPT (fun κ => ((s κ).k1 + (s κ).a1) + (n κ + (s κ).w1))
    (fun κ => (s κ).k1 + (n κ + (s κ).w1))
  out1 : QPT (fun κ => (s κ).k1 + (n κ + (s κ).w1)) (fun κ => 1 + n κ)
  fGen : List Bool → List Bool
  fRecv0 : List Bool → List Bool
  fRecv1 : List Bool → List Bool

/-- The remaining efficiency conditions of the computational setting: the round bound is at
least one and polynomially bounded, the trusted party's steps are polynomial-time computable
with polynomially many coins. -/
def CompProtocol.Efficient {n L : ℕ → ℕ} (F : CompProtocol n L) : Prop :=
  (∀ κ, 1 ≤ F.T κ) ∧
  (∃ q : Polynomial ℕ, ∀ κ, F.T κ ≤ q.eval κ ∧ (F.s κ).mGen ≤ q.eval κ ∧
    (F.s κ).mRecv0 ≤ q.eval κ ∧ (F.s κ).mRecv1 ≤ q.eval κ) ∧
  QAlgorithms.Complexity.PolyTimeComputable F.fGen ∧
  QAlgorithms.Complexity.PolyTimeComputable F.fRecv0 ∧
  QAlgorithms.Complexity.PolyTimeComputable F.fRecv1

/-- **The protocol run at security parameter `κ` with public labels `(ℓ₀, ℓ₁)`**, as a protocol
of the alternating-round model of Definition 4.1 (`QFairEx.Protocol`) on two input registers of
`n κ` qubits. Classical alphabets are bit strings of the lengths `F.s κ`; every step is the
cq-operation of its circuit (`circBranch`), and the trusted party's kernels are the output
laws of its randomized string functions on `1^κ`, its state and the received message. -/
def CompProtocol.protocol {n L : ℕ → ℕ} (F : CompProtocol n L) (κ : ℕ) (ℓ0 ℓ1 : Bits (L κ)) :
    Protocol (Bits (n κ)) (Bits (n κ)) where
  W0 := Bits (F.s κ).w0
  W1 := Bits (F.s κ).w1
  Q0 := Bits (F.s κ).q0
  Q1 := Bits (F.s κ).q1
  K0 := Bits (F.s κ).k0
  K1 := Bits (F.s κ).k1
  C := Bits (F.s κ).c
  B0 := Bits (F.s κ).b0
  B1 := Bits (F.s κ).b1
  A0 := Bits (F.s κ).a0
  A1 := Bits (F.s κ).a1
  D0 := Bits (F.s κ).d0
  D1 := Bits (F.s κ).d1
  T := F.T κ
  aux := fun k => splitM
    (circPrep (F.aux.circuit κ) (appendBits ℓ0 ℓ1) (appendBits (appendBits k.1 k.2.1) k.2.2))
  gen0 := fun _ k y ρ =>
    splitM3 (circBranch (F.gen0.circuit κ) k (appendBits (appendBits y.1 y.2.1) y.2.2) (joinM ρ))
  gen1 := fun _ k y ρ =>
    splitM3 (circBranch (F.gen1.circuit κ) k (appendBits (appendBits y.1 y.2.1) y.2.2) (joinM ρ))
  send0 := fun _ x y ρ =>
    splitM (circBranch (F.send0.circuit κ) (appendBits x.1 x.2) y (joinM ρ))
  send1 := fun _ x y ρ =>
    splitM (circBranch (F.send1.circuit κ) (appendBits x.1 x.2) y (joinM ρ))
  recv0 := fun _ x y ρ =>
    splitM (circBranch (F.recv0.circuit κ) (appendBits (appendBits x.1 x.2.1) x.2.2) y (joinM3 ρ))
  recv1 := fun _ x y ρ =>
    splitM (circBranch (F.recv1.circuit κ) (appendBits (appendBits x.1 x.2.1) x.2.2) y (joinM3 ρ))
  abort0 := fun _ x y ρ =>
    splitM (circBranch (F.abort0.circuit κ) (appendBits x.1 x.2) y (joinM ρ))
  abort1 := fun _ x y ρ =>
    splitM (circBranch (F.abort1.circuit κ) (appendBits x.1 x.2) y (joinM ρ))
  ttpGen := fun _ c y => coinProb F.fGen (F.s κ).mGen (codeNat κ ++ List.ofFn c)
    (List.ofFn (appendBits (appendBits y.1 y.2.1) y.2.2))
  ttpRecv0 := fun _ x y => coinProb F.fRecv0 (F.s κ).mRecv0
    (codeNat κ ++ List.ofFn x.1 ++ optCode x.2) (List.ofFn y)
  ttpRecv1 := fun _ x y => coinProb F.fRecv1 (F.s κ).mRecv1
    (codeNat κ ++ List.ofFn x.1 ++ optCode x.2) (List.ofFn y)
  outAcc0 := fun k ρ => circBranch (F.out0.circuit κ) k (flagBits true) (joinM ρ)
  outRej0 := fun k ρ => circBranch (F.out0.circuit κ) k (flagBits false) (joinM ρ)
  outAcc1 := fun k ρ => circBranch (F.out1.circuit κ) k (flagBits true) (joinM ρ)
  outRej1 := fun k ρ => circBranch (F.out1.circuit κ) k (flagBits false) (joinM ρ)

end QFairEx


