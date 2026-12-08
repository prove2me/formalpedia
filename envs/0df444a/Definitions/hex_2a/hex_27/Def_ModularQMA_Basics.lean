-- Prove2me | Definitions.hex_2a.hex_27.Def_ModularQMA_Basics
-- name    : ModularQMA_Basics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:13.948567+00:00
-- url     : https://prove2.me/theorems/2a27f1a9-961f-5f77-b176-c47f513d228f
-- title:
--   Registers, Clifford+T circuits, density matrices, trace distance, non-uniform QPT algorithms with quantum advice, ≈c and ≈c,ε (§3, §3.1, Definition 4, Definition 29)
-- statement:
--   Conventions of §3 and §3.1 (pp. 8–9). An $n$-qubit register has computational basis $\{0,1\}^n$; operators are complex matrices; $\rho\otimes\sigma$ places $\rho$ on the first wires. Gates are the universal Clifford+T set $\{H,\mathrm{CNOT},T\}$ with gates, instructions and circuit matrices of the published bundle `QMAPerfectCompleteness.Main`. A density matrix is positive semidefinite of trace one; a POVM is a family of positive semidefinite operators summing to the identity; a projector is Hermitian and idempotent. The trace distance is $\tfrac12\|\rho-\sigma\|_1$, written through Helstrom's variational formula $\sup\{\mathrm{Tr}(P(\rho-\sigma)):0\preceq P\preceq I\}$, and its symmetrization `tdSym` for subnormalized states. Negligible functions are the published `PPADSIS.SubexpSIS.Negligible`. A non-uniform QPT algorithm is a family of circuits of polynomial size with a polynomial-size quantum advice state (possibly mixed); classical inputs are written by $X$ gates and outputs are measured. $\rho_\lambda\approx_c\sigma_\lambda$ (Definition 4) if every non-uniform QPT distinguisher has negligible advantage, the negligible function depending on the distinguisher; $\approx_{c,\varepsilon}$ bounds the advantage by $\varepsilon(\lambda)$. Also: distinguishers with classical and quantum input, $H^\theta$, isometries, $\varepsilon=1/q(\lambda)$ for a polynomial $q\ge1$, and the state-dependent norm $\|A\|_\psi^2=\mathrm{Tr}[A^\dagger A\psi]$ (Definition 29).
--
--   **Formalization Note** Measurements and classical computation inside quantum algorithms are deferred into the circuit (reversible computation over $\{H,\mathrm{CNOT},T\}$), which costs polynomial overhead. Every supremum is over a nonempty bounded set.
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, §3, §3.1, pp. 8–9; Definition 29, p. 37

import Mathlib
import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible

set_option autoImplicit false

/-!
# Registers, circuits, states and efficient quantum algorithms (§3, §3.1)

James Bartusek, Jiahui Liu, Giulio Malavolta, *A Modular Approach to Succinct Arguments for QMA*,
arXiv:2606.10408v1, §3 and §3.1 (pp. 8–9): negligible functions, registers, density matrices,
projective measurements and POVMs, trace distance, non-uniform QPT algorithms with quantum advice,
computational indistinguishability `≈c` and `≈c,ε` (Definition 4).

Qubits, gates, instructions, circuits and their matrices are those of the published
`QMAPerfectCompleteness.Main` bundle (a finite gate set given as a list, an instruction placing a
gate on distinct wires, `circuitMatrix` with the head of the list acting first). Negligible
functions are the published `PPADSIS.SubexpSIS.Negligible`.

All parties use the universal gate set `{H, CNOT, T}` (Clifford+T). Classical computation inside
quantum algorithms is reversible computation over this set. `lam` is the security parameter `λ`.
-/

namespace ModularQMA

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable PromiseProblem)

/-! ### Gate set -/

/-- The phase `e^{iπ/4}` of the `T` gate. -/
noncomputable def tPhase : ℂ := Complex.exp (↑(Real.pi / 4) * Complex.I)

theorem tPhase_mul_conj : tPhase * (starRingEnd ℂ) tPhase = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, tPhase, Complex.norm_exp_ofReal_mul_I]
  simp

theorem conj_tPhase_mul : (starRingEnd ℂ) tPhase * tPhase = 1 := by
  rw [mul_comm]; exact tPhase_mul_conj

/-- The matrix of the `T` gate, `diag(1, e^{iπ/4})`. -/
noncomputable def tGateMatrix : Matrix (Basis 1) (Basis 1) ℂ :=
  Matrix.of fun y x => if y = x then (if x 0 then tPhase else 1) else 0

theorem tGateMatrix_mem_unitaryGroup : tGateMatrix ∈ Matrix.unitaryGroup (Basis 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y'
  obtain ⟨a, rfl⟩ : ∃ a, y = ![a] := ⟨y 0, by funext i; fin_cases i; rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, y' = ![b] := ⟨y' 0, by funext i; fin_cases i; rfl⟩
  have hsum : ∀ f : Basis 1 → ℂ, ∑ x, f x = f ![false] + f ![true] := by
    intro f
    have : (Finset.univ : Finset (Basis 1)) = {![false], ![true]} := by decide
    rw [this, Finset.sum_pair (by decide)]
  simp only [Matrix.mul_apply, Matrix.star_apply, tGateMatrix, Matrix.of_apply, hsum]
  cases a <;> cases b <;> simp [tPhase_mul_conj]

/-- The `T` gate `diag(1, e^{iπ/4})`. -/
noncomputable def gateT : Gate := ⟨1, tGateMatrix, tGateMatrix_mem_unitaryGroup⟩

/-- The Clifford+T gate set `{H, CNOT, T}` used by every party (§3.1).
Position `2` is the `T` gate. -/
noncomputable def gatesCT : GateSet := [gateH, gateCNOT, gateT]

/-- Circuits over `{H, CNOT, T}` on `n` wires. -/
abbrev Circ (n : ℕ) := List (Instr gatesCT n)

/-- Total number of gates of a family of circuits indexed by a finite type. -/
def circSize {ι : Type} [Fintype ι] {n : ℕ} (c : ι → Circ n) : ℕ := ∑ i, (c i).length

/-! ### Strings, polynomial bounds, negligible functions -/

/-- `f` is bounded by a polynomial. -/
def PolyBound (f : ℕ → ℕ) : Prop := ∃ P : Polynomial ℕ, ∀ n, f n ≤ P.eval n

/-- Negligible functions (§3, p. 8: `f(λ) = λ^{−ω(1)}`), the published
`PPADSIS.SubexpSIS.Negligible`. -/
abbrev Negligible (μ : ℕ → ℝ) : Prop := PPADSIS.SubexpSIS.Negligible μ

/-- A basis state of `n` qubits as a string. -/
def toBits {n : ℕ} (x : Basis n) : Str := List.ofFn x

/-- A string as a basis state of `n` qubits; missing bits read `0`, extra bits are dropped. -/
def ofBits (n : ℕ) (b : Str) : Basis n := fun i => b.getD i false

/-- The all-zero basis state. -/
def zeroBasis (n : ℕ) : Basis n := fun _ => false

/-- Bitwise XOR of basis states. -/
def bxor {n : ℕ} (a b : Basis n) : Basis n := fun i => xor (a i) (b i)

/-- Inner product over `𝔽₂` of bit strings (§3.1). -/
def dotF2 {n : ℕ} (a b : Basis n) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (a i && b i)) false

/-- The first `a` bits of a basis state of `a + b` qubits. -/
def fstPart {a b : ℕ} (y : Basis (a + b)) : Basis a := fun i => y (Fin.castAdd b i)

/-- The last `b` bits of a basis state of `a + b` qubits. -/
def sndPart {a b : ℕ} (y : Basis (a + b)) : Basis b := fun j => y (Fin.natAdd a j)

/-- Block `i` of a basis state of `k * m` qubits, `k` blocks of `m` qubits. -/
def blockOf {k m : ℕ} (y : Basis (k * m)) (i : Fin k) : Basis m :=
  fun j => y (finProdFinEquiv (i, j))

/-- `k` blocks of `m` qubits as one basis state of `k * m` qubits. -/
def ofBlocks {k m : ℕ} (f : Fin k → Basis m) : Basis (k * m) :=
  fun w => f (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2

/-- Expectation over the uniform distribution on a finite nonempty type. -/
noncomputable def avg {α : Type} [Fintype α] (g : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ a, g a

/-! ### Vectors, density matrices, measurements -/

/-- A pure state vector (possibly subnormalized) of `n` qubits. -/
abbrev Ket (n : ℕ) := EuclideanSpace ℂ (Basis n)

/-- Application of a matrix to a vector. -/
noncomputable def act {ι κ : Type} [Fintype κ] (M : Matrix ι κ ℂ) (v : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (M *ᵥ WithLp.ofLp v)

/-- The computational basis vector `|b⟩`. -/
noncomputable def ketB {ι : Type} [DecidableEq ι] (b : ι) : EuclideanSpace ℂ ι :=
  EuclideanSpace.single b 1

/-- The tensor product `|u⟩ ⊗ |v⟩` of vectors on `a` and `b` qubits, on `a + b` qubits. -/
noncomputable def tensorKet {a b : ℕ} (u : Ket a) (v : Ket b) : Ket (a + b) :=
  WithLp.toLp 2 fun y => u (fstPart y) * v (sndPart y)

/-- A density matrix: positive semidefinite of trace one. -/
def IsDensity {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- `|ψ⟩⟨ψ|`. -/
noncomputable def pureDM {ι : Type} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun y z => ψ y * star (ψ z)

/-- `|b⟩⟨b|` for a basis state `b`. -/
def basisDM {ι : Type} [DecidableEq ι] (b : ι) : Matrix ι ι ℂ :=
  Matrix.of fun y z => if y = b ∧ z = b then 1 else 0

/-- `|0^n⟩⟨0^n|`. -/
def zeroDM (n : ℕ) : Matrix (Basis n) (Basis n) ℂ := basisDM (zeroBasis n)

/-- `ρ ⊗ σ` on `a + b` qubits (the first `a` wires carry `ρ`). -/
def tensorDM {a b : ℕ} (ρ : Matrix (Basis a) (Basis a) ℂ) (σ : Matrix (Basis b) (Basis b) ℂ) :
    Matrix (Basis (a + b)) (Basis (a + b)) ℂ :=
  Matrix.of fun y z => ρ (fstPart y) (fstPart z) * σ (sndPart y) (sndPart z)

/-- `ρ^{⊗k}` on `k * m` qubits (copy `i` is block `i`). -/
def tpowDM {m : ℕ} (ρ : Matrix (Basis m) (Basis m) ℂ) (k : ℕ) :
    Matrix (Basis (k * m)) (Basis (k * m)) ℂ :=
  Matrix.of fun y z => ∏ i : Fin k, ρ (blockOf y i) (blockOf z i)

/-- Conjugation `ρ ↦ U ρ U†`. -/
noncomputable def conjM {ι κ : Type} [Fintype ι] (U : Matrix κ ι ℂ) (ρ : Matrix ι ι ℂ) :
    Matrix κ κ ℂ :=
  U * ρ * Uᴴ

/-- Partial trace over the first `a` qubits of `a + b`. -/
noncomputable def ptraceFst {a b : ℕ} (ρ : Matrix (Basis (a + b)) (Basis (a + b)) ℂ) :
    Matrix (Basis b) (Basis b) ℂ :=
  Matrix.of fun y z => ∑ u : Basis a, ρ (Fin.append u y) (Fin.append u z)

/-- `⟨u|ρ|u⟩` on the first `a` qubits of `a + b`: the subnormalized state of the last `b` qubits
when the first `a` qubits are measured in the computational basis with outcome `u`. -/
def projFst {a b : ℕ} (u : Basis a) (ρ : Matrix (Basis (a + b)) (Basis (a + b)) ℂ) :
    Matrix (Basis b) (Basis b) ℂ :=
  Matrix.of fun y z => ρ (Fin.append u y) (Fin.append u z)

/-- Writing the classical string `x` into the wires `w` by `X` gates: `w[i]` is flipped iff bit
`i` of `x` is set (bits beyond `w`, or wires beyond `x`, have no effect). -/
def loadX {n : ℕ} (w : List (Fin n)) (x : Str) : Matrix (Basis n) (Basis n) ℂ :=
  Matrix.of fun y z =>
    if y = (fun a => xor (z a) ((w.zip x).any fun p => decide (p.1 = a) && p.2)) then 1 else 0

/-- The projector of the computational-basis measurement of the wires `w` with outcome `c`
(`w.map y = c`). -/
def outcomeProj {n : ℕ} (w : List (Fin n)) (c : Str) : Matrix (Basis n) (Basis n) ℂ :=
  Matrix.diagonal fun y => if w.map y = c then 1 else 0

/-- A POVM: positive semidefinite operators summing to the identity (§3.1). -/
def IsPOVM {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O] (M : O → Matrix ι ι ℂ) : Prop :=
  (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1

/-- An orthogonal projector. -/
def IsProjector {ι : Type} [Fintype ι] (P : Matrix ι ι ℂ) : Prop := Pᴴ = P ∧ P * P = P

/-- The trace distance `½‖ρ - σ‖₁` (§3.1), through Helstrom's variational formula
`sup {Tr(P(ρ - σ)) : 0 ⪯ P ⪯ I}`, which is `½‖ρ - σ‖₁` for Hermitian `ρ - σ` of trace zero and
`½‖ρ-σ‖₁ + ½ Tr(ρ - σ)` for a general Hermitian difference. The set is nonempty (`P = 0`) and
bounded, so the supremum is attained and finite. Used only for differences of states of equal
trace. -/
noncomputable def traceDist {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  sSup {r | ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧ r = ((P * (ρ - σ)).trace).re}

/-- The symmetric trace distance `max(traceDist ρ σ, traceDist σ ρ)`, which equals
`½‖ρ − σ‖₁ + ½|Tr(ρ − σ)|` for Hermitian `ρ, σ`; it is `½‖ρ − σ‖₁` for equal traces and is used
for subnormalized states, where the one-sided Helstrom supremum is not symmetric. -/
noncomputable def tdSym {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  max (traceDist ρ σ) (traceDist σ ρ)

/-! ### Efficient classical computation -/

/-- `f` is computed by a multi-stack machine (Mathlib's `Turing.FinTM2`) that halts on input `w`
with `f w` on its output stack within `T w` steps. -/
def ComputableWithin (f : Str → Str) (T : Str → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool, ∀ w,
    Nonempty (Turing.TM2OutputsInTime c.tm (w.map c.inputAlphabet.invFun)
      (some ((f w).map c.outputAlphabet.invFun)) (T w))

/-- The input `(1^λ, x)`: `λ` in unary, then `x`. -/
def inputCode (lam : ℕ) (x : Str) : Str := encNat lam ++ x

/-! ### Non-uniform QPT algorithms with quantum advice -/

/-- A quantum algorithm with classical input and classical output at one security parameter:
on input `x` it starts from its advice state, writes `x` into the wires `inW`, applies `circ`,
and measures the wires `outW` in the computational basis. The advice is an arbitrary state
(§3.1, p. 9: "initialized with a quantum advice state `τ_λ` of polynomial number of qubits");
mixed advice is allowed. -/
structure QAlg where
  /-- Number of qubits. -/
  n : ℕ
  /-- The advice state. -/
  advice : Matrix (Basis n) (Basis n) ℂ
  /-- Input wires. -/
  inW : List (Fin n)
  /-- The circuit. -/
  circ : Circ n
  /-- Output wires. -/
  outW : List (Fin n)

/-- The probability that `A` outputs `y` on input `x`. -/
noncomputable def QAlg.prob (A : QAlg) (x y : Str) : ℝ :=
  ((outcomeProj A.outW y * conjM (circuitMatrix A.circ * loadX A.inW x) A.advice).trace).re

/-- Size: qubits plus gates. -/
def QAlg.size (A : QAlg) : ℕ := A.n + A.circ.length

/-- A non-uniform QPT algorithm: polynomial size, density-matrix advice (§3.1). -/
def IsQPTAlg (A : ℕ → QAlg) : Prop :=
  (∀ lam, IsDensity (A lam).advice) ∧ PolyBound fun lam => (A lam).size

/-- A quantum distinguisher with quantum input on `k` qubits at one security parameter: the input
occupies the first `k` wires, the advice the remaining `w`; it applies `circ` and measures the
wire `out` (outcome `1` = accept). -/
structure QDist (k : ℕ) where
  /-- Advice qubits. -/
  w : ℕ
  /-- The advice state. -/
  advice : Matrix (Basis w) (Basis w) ℂ
  /-- The circuit. -/
  circ : Circ (k + w)
  /-- The output wire. -/
  out : Fin (k + w)

/-- Probability that the distinguisher accepts the state `ρ`. -/
noncomputable def QDist.accept {k : ℕ} (D : QDist k) (ρ : Matrix (Basis k) (Basis k) ℂ) : ℝ :=
  ((outcomeProj [D.out] [true] * conjM (circuitMatrix D.circ) (tensorDM ρ D.advice)).trace).re

/-- A non-uniform QPT distinguisher on quantum inputs of `k λ` qubits. -/
def IsQPTDist {k : ℕ → ℕ} (D : (lam : ℕ) → QDist (k lam)) : Prop :=
  (∀ lam, IsDensity (D lam).advice) ∧ PolyBound fun lam => (D lam).w + (D lam).circ.length

/-- Computational indistinguishability `≈c` of two families of states (§3.1): every non-uniform QPT
distinguisher with quantum advice has negligible advantage. -/
def CompIndist {k : ℕ → ℕ} (ρ σ : (lam : ℕ) → Matrix (Basis (k lam)) (Basis (k lam)) ℂ) : Prop :=
  ∀ D : (lam : ℕ) → QDist (k lam), IsQPTDist D →
    Negligible fun lam => |(D lam).accept (ρ lam) - (D lam).accept (σ lam)|

/-! ### Partial traces, isometries -/

/-- Partial trace keeping the wires `keep` (in order) of an `N`-qubit operator (the other wires are
traced out). -/
noncomputable def ptraceKeep {N k : ℕ} (keep : Fin k → Fin N) (ρ : Matrix (Basis N) (Basis N) ℂ) :
    Matrix (Basis k) (Basis k) ℂ :=
  Matrix.of fun y z => ∑ u : Basis N,
    if u ∘ keep = y then
      ρ u (fun i => if h : ∃ j, keep j = i then z (Classical.choose h) else u i)
    else 0

/-- Partial trace over the last `b` qubits of `a + b`. -/
def ptraceSnd {a b : ℕ} (ρ : Matrix (Basis (a + b)) (Basis (a + b)) ℂ) :
    Matrix (Basis a) (Basis a) ℂ :=
  Matrix.of fun y z => ∑ u : Basis b, ρ (Fin.append y u) (Fin.append z u)

/-- An isometry `V : ℂ^ι → ℂ^κ`: `V†V = 1`. -/
def IsIsometry {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (V : Matrix κ ι ℂ) : Prop :=
  Vᴴ * V = 1

/-! ### Single-qubit and Pauli matrices -/

/-- The Hadamard matrix on one qubit. -/
noncomputable def hadM : Matrix (Basis 1) (Basis 1) ℂ :=
  Matrix.of fun y z => if y 0 && z 0 then -(1 / Real.sqrt 2 : ℂ) else (1 / Real.sqrt 2 : ℂ)

/-- `H^θ = ⊗_i H^{θ_i}` on `n` qubits. -/
noncomputable def hadPow {n : ℕ} (θ : Basis n) : Matrix (Basis n) (Basis n) ℂ :=
  Matrix.of fun y z => ∏ i : Fin n,
    if θ i then (if y i && z i then -(1 / Real.sqrt 2 : ℂ) else (1 / Real.sqrt 2 : ℂ))
    else (if y i = z i then 1 else 0)

/-! ### Distinguishers with classical and quantum input -/

/-- A quantum distinguisher at one security parameter that receives a classical string and a
quantum state on `k` qubits: the quantum input occupies the first `k` wires, the advice the
remaining `w`; the classical input is written into the wires `inW` by `X` gates; it applies
`circ` and measures the wire `out` (outcome `1` = output `1`). -/
structure QCDist (k : ℕ) where
  /-- Advice and work qubits. -/
  w : ℕ
  /-- The advice state. -/
  advice : Matrix (Basis w) (Basis w) ℂ
  /-- Wires receiving the classical input. -/
  inW : List (Fin (k + w))
  /-- The circuit. -/
  circ : Circ (k + w)
  /-- The output wire. -/
  out : Fin (k + w)

/-- Probability that the distinguisher outputs `1` on classical input `x` and the (possibly
subnormalized) state `ρ`; linear in `ρ`. -/
noncomputable def QCDist.accept {k : ℕ} (D : QCDist k) (x : Str)
    (ρ : Matrix (Basis k) (Basis k) ℂ) : ℝ :=
  ((outcomeProj [D.out] [true] *
    conjM (circuitMatrix D.circ * loadX D.inW x) (tensorDM ρ D.advice)).trace).re

/-- A non-uniform QPT distinguisher with classical and quantum input on `k λ` qubits. -/
def IsQPTQCDist {k : ℕ → ℕ} (D : (lam : ℕ) → QCDist (k lam)) : Prop :=
  (∀ lam, IsDensity (D lam).advice) ∧ PolyBound fun lam => (D lam).w + (D lam).circ.length

/-! ### `≈c,ε` and inverse-polynomial parameters -/

/-- `ρ_λ ≈c,ε σ_λ` (Definition 4, p. 9): every non-uniform QPT distinguisher has advantage at most
`ε(λ)` for every `λ`. -/
def CompIndistUpTo {k : ℕ → ℕ} (ρ σ : (lam : ℕ) → Matrix (Basis (k lam)) (Basis (k lam)) ℂ)
    (ε : ℕ → ℝ) : Prop :=
  ∀ D : (lam : ℕ) → QDist (k lam), IsQPTDist D →
    ∀ lam, |(D lam).accept (ρ lam) - (D lam).accept (σ lam)| ≤ ε lam

/-- A positive polynomial: `q(λ) ≥ 1` for every `λ`. The parameter `ε = 1/poly(λ)` of the paper
is `ε(λ) = 1/q(λ)` for such a `q` (§3 and Definitions 6, 11, 13, 19). -/
def PosPoly (q : Polynomial ℕ) : Prop := ∀ lam, 1 ≤ q.eval lam

/-- `ε(λ) = 1/q(λ)`. -/
noncomputable def invPoly (q : Polynomial ℕ) (lam : ℕ) : ℝ := 1 / ((q.eval lam : ℕ) : ℝ)

/-! ### The state-dependent norm (Definition 29) -/

/-- The squared state-dependent (semi)norm `‖A‖²_ψ = Tr[A†Aψ]` (Definition 29, p. 37), for a
positive semidefinite (possibly subnormalized) `ψ`. -/
noncomputable def sdNormSq {ι : Type} [Fintype ι] (A ψ : Matrix ι ι ℂ) : ℝ :=
  ((Aᴴ * A * ψ).trace).re

end ModularQMA


