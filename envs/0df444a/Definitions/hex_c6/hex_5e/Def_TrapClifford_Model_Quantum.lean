-- Prove2me | Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
-- name    : TrapClifford_Model_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:02.307481+00:00
-- url     : https://prove2.me/theorems/c65ecd76-7e48-5c35-be47-688a0a823c46
-- title:
--   Quantum circuits, quantum algorithms, computational indistinguishability, implementations, diamond distance
-- statement:
--   **Quantum circuits.** A circuit has $N$ qubits and a list of gates from $\{X,H,P,T,\mathrm{CX}\}$, with $P=\mathrm{diag}(1,i)$ and $T=\mathrm{diag}(1,e^{i\pi/4})$; gates act on any qubits (all-to-all connectivity). It acts on state vectors in $\mathbb C^{\{0,1\}^N}$. A circuit is **Clifford** if it uses only $X,H,P,\mathrm{CX}$ (the basic Clifford gates of Section 3). Its size is its gate count; its depth is the number of layers when each gate is placed right after the earlier gates sharing a qubit with it. Circuits have a fixed word encoding.
--
--   **Quantum algorithms.** A quantum algorithm consists of a word-RAM program that maps the classical input $x$ to (the encoding of) a circuit, the run of that circuit on $|0^N\rangle$ followed by a measurement of every qubit, and a word-RAM program that maps $x$ and the outcome to the output. Its time is the pre-processing steps plus the gate count plus the post-processing steps. $\Pr[A(x)\in E]$ within a time budget $B$ counts only runs of total time at most $B$. A **QPT distinguisher** is such an algorithm with budget $(n+2)^k$.
--
--   **Indistinguishability.** An input law assigns to each $n$ the expectation functional $g\mapsto\mathbb E[g(\text{input})]$ on word-encoded inputs; laws are given by distributions, by uniform distributions on finite sets, or by the outputs of samplers. Two laws $L_1,L_2$ are **computationally indistinguishable** ($\approx_c$, Section 1.3) if for every quantum algorithm $A$ and exponent $k$,
--   $$n\mapsto\bigl|\Pr_{L_1}[A=1]-\Pr_{L_2}[A=1]\bigr|\quad(\text{budget }(n+2)^k)$$
--   is negligible. An advice string may be prepended to every input (nonuniform distinguishers, footnote 6).
--
--   **Implementations.** A circuit $Q$ on $N\ge n$ qubits **implements** an $n$-qubit operator $V$ with clean ancillas up to phase if there is a unit scalar $\lambda$ with
--   $$Q\bigl(|\psi\rangle\otimes|0\rangle^{\otimes(N-n)}\bigr)=\lambda\,\bigl(V|\psi\rangle\otimes|0\rangle^{\otimes(N-n)}\bigr)\quad\text{for every }|\psi\rangle .$$
--   The channel of $Q$ on its first $n$ qubits starts the ancillas in $|0\rangle$ and traces them out; its Kraus operators are $(I\otimes\langle a|)U_Q(I\otimes|0\rangle)$. Two maps with Kraus families $\Phi,\Psi$ are within **half diamond distance** $\eta$ if
--   $$\tfrac12\bigl\|(\mathrm{id}_R\otimes\Phi)(\rho)-(\mathrm{id}_R\otimes\Psi)(\rho)\bigr\|_1\le\eta$$
--   for every reference dimension and every density operator $\rho$.
--
--   These objects express the paper's pseudorandomness (Definition 2.1(ii)), the trapdoor quantum circuits of Section 3.2, and the Section 4 notions of implementation and approximate implementation.
--
--   **Formalization Note** Gates naming a qubit beyond $N$, or a CX with equal control and target, act as the identity. Trace norms and density operators are the published `WildeQIT.traceDist` and `WildeQIT.IsDensityOperator`. Closeness is stated as a universal bound, so no supremum is taken.
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, Section 1.3 (p. 5); Section 3 (p. 17); Section 3.2 (p. 18); Section 4.2 (p. 24); Theorem 4.8 (p. 25)

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_25.hex_d4.Def_WildeQIT_traceDist
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM

set_option autoImplicit false

open scoped ENNReal Kronecker
open Matrix

namespace TrapClifford

/-!
# Quantum circuits, quantum algorithms and computational indistinguishability

Hhan–Lee, arXiv:2610.01848v1. Section 1.3 (p. 5): "computational indistinguishability against
any quantum polynomial-time (QPT) distinguishers". Section 3 (p. 17) and Section 3.2 (p. 18):
quantum circuits are counted in "basic Clifford gates X, H, P, CX" and ancilla qubits, "with gates
allowed between any pair of qubits". Distinguishers and the quantum algorithm of Theorem 4.8 are
quantum algorithms: a classical word-RAM computation producing a quantum circuit over the
Clifford+T gate set, a measurement of every qubit, and a classical post-processing.
-/

/-- The decoding of a word list `o` by an encoding `enc`: some preimage, if there is one. -/
noncomputable def decodeVia {α : Type} (enc : α → List ℕ) (o : List ℕ) : Option α :=
  open Classical in if h : ∃ a, enc a = o then some (Classical.choose h) else none

/-- A gate on qubits indexed by natural numbers: the basic Clifford gates `X`, `H`,
`P = diag(1, i)`, `CX` (control, target) and the non-Clifford gate `T = diag(1, e^{iπ/4})`. -/
inductive QGate : Type
  | X (i : ℕ)
  | H (i : ℕ)
  | P (i : ℕ)
  | T (i : ℕ)
  | CX (c t : ℕ)

/-- A quantum circuit: a number of qubits and a list of gates, applied first to last. -/
structure QCircuit where
  nq : ℕ
  gates : List QGate

/-- State vectors of `N` qubits in the computational basis `{0,1}^N`. -/
abbrev QState (N : ℕ) : Type := (Fin N → Bool) → ℂ

/-- The action of one gate on an `N`-qubit state vector. A gate naming a qubit `≥ N` (or a `CX`
with equal control and target) acts as the identity. -/
noncomputable def QGate.act (N : ℕ) : QGate → QState N → QState N
  | .X i, ψ => if h : i < N then fun y => ψ (Function.update y ⟨i, h⟩ (!y ⟨i, h⟩)) else ψ
  | .H i, ψ => if h : i < N then fun y =>
      ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (Function.update y ⟨i, h⟩ false) +
        (if y ⟨i, h⟩ then -1 else 1) * ψ (Function.update y ⟨i, h⟩ true)) else ψ
  | .P i, ψ => if h : i < N then fun y => (if y ⟨i, h⟩ then Complex.I else 1) * ψ y else ψ
  | .T i, ψ => if h : i < N then fun y =>
      (if y ⟨i, h⟩ then Complex.exp (Real.pi / 4 * Complex.I) else 1) * ψ y else ψ
  | .CX c t, ψ => if h : c < N ∧ t < N ∧ c ≠ t then fun y =>
      ψ (if y ⟨c, h.1⟩ then Function.update y ⟨t, h.2.1⟩ (!y ⟨t, h.2.1⟩) else y) else ψ

/-- The state produced by the circuit from `ψ`. -/
noncomputable def QCircuit.run (C : QCircuit) (ψ : QState C.nq) : QState C.nq :=
  C.gates.foldl (fun φ g => g.act C.nq φ) ψ

/-- The computational basis vector `|x⟩`. -/
def basisVec {N : ℕ} (x : Fin N → Bool) : QState N := fun y => if y = x then 1 else 0

/-- The unitary matrix of the circuit: column `x` is the image of `|x⟩`. -/
noncomputable def QCircuit.toMatrix (C : QCircuit) : Matrix (Fin C.nq → Bool) (Fin C.nq → Bool) ℂ :=
  fun y x => C.run (basisVec x) y

/-- The circuit uses only the basic Clifford gates `X, H, P, CX`. -/
def QCircuit.IsClifford (C : QCircuit) : Prop := ∀ g ∈ C.gates, ∀ i, g ≠ QGate.T i

/-- The gate count. -/
def QCircuit.size (C : QCircuit) : ℕ := C.gates.length

/-- The circuit depth: the number of layers when every gate is placed in the earliest layer after
all earlier gates sharing a qubit with it (gates on disjoint qubits run in parallel). -/
def QCircuit.depth (C : QCircuit) : ℕ :=
  (C.gates.foldl (fun (acc : (ℕ → ℕ) × ℕ) g =>
      match g with
      | .CX c t =>
        let l := max (acc.1 c) (acc.1 t) + 1
        (Function.update (Function.update acc.1 c l) t l, max acc.2 l)
      | .X i | .H i | .P i | .T i =>
        let l := acc.1 i + 1
        (Function.update acc.1 i l, max acc.2 l))
    ((fun _ => 0), 0)).2

/-- Word encoding of a gate. -/
def QGate.code : QGate → List ℕ
  | .X i => [0, i, 0]
  | .H i => [1, i, 0]
  | .P i => [2, i, 0]
  | .T i => [3, i, 0]
  | .CX c t => [4, c, t]

/-- Word encoding of a circuit: `[nq, #gates]` followed by three words per gate. -/
def QCircuit.encode (C : QCircuit) : List ℕ :=
  C.nq :: C.gates.length :: C.gates.flatMap QGate.code

/-- Bits of a computational basis string, as `0/1` words. -/
def bitsOf {N : ℕ} (y : Fin N → Bool) : List ℕ := List.ofFn fun i => if y i then 1 else 0

/-- The all-zero basis state `|0^N⟩`. -/
def ket0 (N : ℕ) : QState N := basisVec fun _ => false

/-- A **quantum algorithm**: a word-RAM program `pre` that maps the classical input to (the
encoding of) a quantum circuit, which is run on `|0…0⟩` and measured in the computational basis,
and a word-RAM program `post` that maps the input and the measurement outcome to the output. -/
structure QAlg where
  pre : Program
  post : Program
  κ : ℕ

open Classical in
/-- `Pr[A(x) halts within total time B with an output satisfying E]` at size parameter `n` (word
size `wordSize κ n`). The time is the number of `pre` steps, plus the gate count, plus the number
of `post` steps; runs exceeding `B` count as failures. The probability is over both random tapes
and the measurement outcome. -/
noncomputable def QAlg.probWithin (A : QAlg) (n B : ℕ) (x : List ℕ) (E : List ℕ → Prop) : ℝ≥0∞ :=
  (∑ τ : Fin B → Fin (2 ^ wordSize A.κ n),
    match decodeVia QCircuit.encode (run A.pre (wordSize A.κ n) (tapeOf τ) x B).output with
    | none => 0
    | some C =>
      if (run A.pre (wordSize A.κ n) (tapeOf τ) x B).halted = true ∧
          (run A.pre (wordSize A.κ n) (tapeOf τ) x B).time + C.size ≤ B then
        ∑ y : Fin C.nq → Bool, ENNReal.ofReal (‖C.run (ket0 C.nq) y‖ ^ 2) *
          TrapClifford.probWithin A.post (wordSize A.κ n) (x ++ C.nq :: bitsOf y)
            (B - (run A.pre (wordSize A.κ n) (tapeOf τ) x B).time - C.size) E
      else 0) / ((2 : ℝ≥0∞) ^ wordSize A.κ n) ^ B

/-- The input `x` preceded by an advice string (with its length). -/
def withAdvice (adv : List ℕ) (x : List ℕ) : List ℕ := adv.length :: (adv ++ x)

/-- An **input law**: a family, indexed by `n`, of expectation functionals
`g ↦ E[g(input)]` on nonnegative functions of the word-encoded input. -/
abbrev InputLaw : Type := ℕ → (List ℕ → ℝ≥0∞) → ℝ≥0∞

/-- The input law of a family of distributions `μ n` on objects, encoded by `enc n`. -/
noncomputable def pmfLaw {X : ℕ → Type} (μ : (n : ℕ) → PMF (X n)) (enc : (n : ℕ) → X n → List ℕ) :
    InputLaw :=
  fun n g => ∑' x, μ n x * g (enc n x)

/-- The input law of the uniform distribution `Unif(S n)` on a finite set, encoded by `enc n`. -/
noncomputable def unifLaw {X : ℕ → Type} (S : (n : ℕ) → Set (X n)) (enc : (n : ℕ) → X n → List ℕ) :
    InputLaw :=
  fun n g => (∑' x : S n, g (enc n x)) / (Nat.card (S n) : ℝ≥0∞)

/-- The input law `L` with the advice string `adv n` prepended to every input. -/
def adviceLaw (adv : ℕ → List ℕ) (L : InputLaw) : InputLaw :=
  fun n g => L n fun x => g (withAdvice (adv n) x)

/-- The advantage `|Pr_{L₁}[A = 1] − Pr_{L₂}[A = 1]|` of the quantum algorithm `A` run with time
budget `B` at parameter `n`. -/
noncomputable def advantage (A : QAlg) (B : ℕ) (L₁ L₂ : InputLaw) (n : ℕ) : ℝ :=
  |(L₁ n fun x => A.probWithin n B x (· = [1])).toReal -
    (L₂ n fun x => A.probWithin n B x (· = [1])).toReal|

/-- **Computational indistinguishability against QPT distinguishers** (`≈_c`, p. 5): for every
quantum algorithm `A` and every exponent `k`, the advantage of `A` run within `(n+2)^k` steps is
negligible in `n`. -/
def CompIndist (L₁ L₂ : InputLaw) : Prop :=
  ∀ (A : QAlg) (k : ℕ),
    PPADSIS.SubexpSIS.Negligible (fun n => advantage A ((n + 2) ^ k) L₁ L₂ n)

/-- The data state `ψ` on the first `n` of `N` qubits, with every other (ancilla) qubit in `|0⟩`:
`|ψ⟩ ⊗ |0⟩^{⊗(N-n)}`. -/
def embedAnc (n N : ℕ) (ψ : QState n) : QState N :=
  open Classical in fun y =>
    if h : n ≤ N ∧ ∀ i : Fin N, n ≤ i.val → y i = false then ψ (fun j => y (Fin.castLE h.1 j))
    else 0

/-- The circuit `Q` **implements** the `n`-qubit operator `V` with clean ancillas, up to a global
phase: its first `n` qubits are the data register and
`Q(|ψ⟩ ⊗ |0⟩^{⊗r}) = λ · (V|ψ⟩ ⊗ |0⟩^{⊗r})` for every `|ψ⟩`, with one unit scalar `λ`
(Section 3.2, p. 18; Section 4.2, p. 24: "maps |ϕ⟩|0*⟩ to C|ϕ⟩|0*⟩"). -/
def ImplementsUpToPhase (Q : QCircuit) (n : ℕ) (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Prop :=
  n ≤ Q.nq ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ ψ : QState n, Q.run (embedAnc n Q.nq ψ) = c • embedAnc n Q.nq (V *ᵥ ψ)

/-- Merge a data basis string on the first `n` qubits with the remaining bits of `a`. -/
def mergeAnc {n N : ℕ} (d : Fin n → Bool) (a : Fin N → Bool) : Fin N → Bool :=
  fun i => if h : i.val < n then d ⟨i.val, h⟩ else a i

/-- Ancilla basis strings: assignments of `N` qubits that vanish on the first `n` (data) qubits. -/
abbrev AncIdx (n N : ℕ) : Type := {a : Fin N → Bool // ∀ i : Fin N, i.val < n → a i = false}

/-- Kraus operators of the **channel of a circuit on its first `n` qubits**: ancillas start in
`|0⟩` and are traced out at the end, `K_a = (I ⊗ ⟨a|) U (I ⊗ |0⟩)`. -/
noncomputable def ancKraus (Q : QCircuit) (n : ℕ) (a : AncIdx n Q.nq) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x => Q.toMatrix (mergeAnc y a.1) (mergeAnc x fun _ => false)

/-- The action `(id_R ⊗ Φ)(ρ) = Σ_i (I_R ⊗ K_i) ρ (I_R ⊗ K_i)†` of a map with Kraus family `K`
on a state of a reference system `R = Fin r` and the input system. -/
noncomputable def refApply {ι a b : Type} [Fintype ι] [Fintype a] [Fintype b]
    (K : ι → Matrix b a ℂ) (r : ℕ) (ρ : Matrix (Fin r × a) (Fin r × a) ℂ) :
    Matrix (Fin r × b) (Fin r × b) ℂ :=
  ∑ i, ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ K i) * ρ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ K i)ᴴ

/-- Two maps given by Kraus families are within **half diamond distance** `η`:
`½‖Φ − Ψ‖_⋄ ≤ η`, i.e. for every reference dimension `r` and every density operator `ρ` on
`R ⊗ A`, `½‖(id ⊗ Φ)(ρ) − (id ⊗ Ψ)(ρ)‖₁ ≤ η`. -/
def HalfDiamondLE {ι κ a b : Type} [Fintype ι] [Fintype κ] [Fintype a] [Fintype b]
    [DecidableEq b] (Φ : ι → Matrix b a ℂ) (Ψ : κ → Matrix b a ℂ) (η : ℝ) : Prop :=
  ∀ (r : ℕ) (ρ : Matrix (Fin r × a) (Fin r × a) ℂ), WildeQIT.IsDensityOperator ρ →
    (1 / 2 : ℝ) * WildeQIT.traceDist (refApply Φ r ρ) (refApply Ψ r ρ) ≤ η

end TrapClifford


