-- Prove2me | Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
-- name    : OracleDistill_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:28:40.610483+00:00
-- url     : https://prove2.me/theorems/1a0efd9b-054d-5928-8bf5-5ef63e15f84d
-- title:
--   Qubit registers, superoperators, channels, trace norm, diamond norm, Pauli strings, depolarizing and dephasing channels
-- statement:
--   Finite-dimensional substrate. A register of k qubits has basis {0,1}^k; operators are complex matrices; a superoperator is a linear map of matrices; a quantum channel is a linear map with a finite Kraus representation ∑ K_i ρ K_i†, ∑ K_i†K_i = I. The trace norm is the sum of singular values. The diamond norm ‖Φ‖⋄ is the supremum, over every finite reference register ℂ^k and every state ρ on input ⊗ reference, of ‖(Φ ⊗ id)(ρ)‖₁ (unhalved). Pauli X, Y, Z, Hadamard, Z strings Z^a and X strings X^a, Hamming weight, the depolarizing channel D_p(ρ) = (1−p)ρ + (p/3)(XρX + YρY + ZρZ), the dephasing channel D^Z_p(ρ) = (1−p)ρ + pZρZ, tensor products of channels, partial traces, and the exponential of a superoperator.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Table IV, p. 28; Eq. (12), p. 7; Appendix A 3, p. 30

import Mathlib

/-!
# Oracle Distillation — qubits, operators, channels, trace and diamond norms

R. Shen and S. Choi, *Oracle Distillation*, arXiv:2609.31596v1: notation of Table IV (PDF 28-29),
Eqs. (7)-(12) (PDF 6-7), Appendix A 3 (PDF 30), Eq. (H4) (PDF 97).

* A register of `k` qubits has computational basis `Bits k = Fin k → Bool` (`true` = `|1⟩`).
* Operators on a finite-dimensional space with basis `a` are complex matrices `Matrix a a ℂ`;
  a superoperator is a `ℂ`-linear map `Superop a b` of matrices.
* A quantum channel is a linear map with a finite Kraus representation `ρ ↦ ∑ᵢ Kᵢ ρ Kᵢ†`,
  `∑ᵢ Kᵢ† Kᵢ = I` (finite dimension: equivalent to completely positive and trace preserving).
* `traceNorm` is the sum of singular values; `dnorm` is the (unhalved) diamond norm, the supremum
  over every finite reference system `Fin k` and every state on input ⊗ reference.
-/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- Computational basis of a register of `k` qubits: bitstrings `{0,1}^k`, `true` = `|1⟩`. -/
abbrev Bits (k : ℕ) := Fin k → Bool

/-- Superoperators: complex-linear maps from operators on `ℂ^a` to operators on `ℂ^b`. -/
abbrev Superop (a b : Type) := Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ

/-- A density operator (state): positive semidefinite with unit trace. -/
def IsDensity {a : Type} [Fintype a] (ρ : Matrix a a ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Trace norm `‖X‖₁` (Table IV, PDF 28): the sum of the singular values of `X`, i.e. of the square
roots of the eigenvalues of `X†X`. -/
def traceNorm {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (X : Matrix a b ℂ) : ℝ :=
  ∑ i, Real.sqrt ((posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues i)

/-- Vector 2-norm `‖|ψ⟩‖₂ = √⟨ψ|ψ⟩` (Table IV, PDF 28). -/
def vnorm {a : Type} [Fintype a] (v : a → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-- Inner product `⟨ψ|φ⟩`, antilinear in the first argument. -/
def ip {a : Type} [Fintype a] (ψ φ : a → ℂ) : ℂ := ∑ i, star (ψ i) * φ i

/-- A unit vector (pure state). -/
def IsUnitVec {a : Type} [Fintype a] (ψ : a → ℂ) : Prop := ∑ i, ‖ψ i‖ ^ 2 = 1

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def proj {a : Type} (ψ : a → ℂ) : Matrix a a ℂ := fun i j => ψ i * star (ψ j)

/-- A computational basis vector `|z⟩`. -/
def ket {a : Type} [DecidableEq a] (z : a) : a → ℂ := fun i => if i = z then 1 else 0

/-- The Kraus map `ρ ↦ ∑ᵢ Kᵢ ρ Kᵢ†`. -/
def krausMap {a b ι : Type} [Fintype a] [Fintype ι] (K : ι → Matrix b a ℂ) : Superop a b where
  toFun X := ∑ i, K i * X * (K i)ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum]

/-- The conjugation channel `X ↦ V X V†` of an operator `V` (unitary channel `U(·) = U(·)U†` when
`V = U` is unitary, isometry channel when `V` is an isometry). -/
def conjChan {a b : Type} [Fintype a] (V : Matrix b a ℂ) : Superop a b where
  toFun X := V * X * Vᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

/-- A quantum channel: a linear map with a finite Kraus representation whose Kraus operators
satisfy `∑ᵢ Kᵢ† Kᵢ = I` (completely positive and trace preserving). -/
def IsChannel {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (Φ : Superop a b) : Prop :=
  ∃ (k : ℕ) (K : Fin k → Matrix b a ℂ), ∑ i, (K i)ᴴ * K i = 1 ∧ Φ = krausMap K

/-- Tensor product `Φ ⊗ Ψ` of two superoperators, defined on matrix units:
`(Φ ⊗ Ψ)(|a₁⟩⟨a₂| ⊗ |c₁⟩⟨c₂|) = Φ(|a₁⟩⟨a₂|) ⊗ Ψ(|c₁⟩⟨c₂|)`. -/
def tensorMap {a b c d : Type} [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    (Φ : Superop a b) (Ψ : Superop c d) : Superop (a × c) (b × d) where
  toFun X := Matrix.of fun i j => ∑ a₁, ∑ a₂, ∑ c₁, ∑ c₂,
    X (a₁, c₁) (a₂, c₂) * Φ (single a₁ a₂ 1) i.1 j.1 * Ψ (single c₁ c₂ 1) i.2 j.2
  map_add' X Y := by
    ext i j; simp [Matrix.add_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j; simp [Matrix.smul_apply, Matrix.of_apply, Finset.mul_sum, mul_assoc]

/-- Tensor product `⊗ᵢ Φᵢ` of a finite family of superoperators acting on the factors of
`ι → α` (e.g. `D_p^{⊗(n+m)}`, `Rec_rep^{⊗k}`, `(E^Z_f)^{⊗L}`), defined on matrix units. -/
def piMap {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Φ : ι → Superop α β) : Superop (ι → α) (ι → β) where
  toFun X := Matrix.of fun y₁ y₂ => ∑ x₁, ∑ x₂,
    X x₁ x₂ * ∏ i, Φ i (single (x₁ i) (x₂ i) 1) (y₁ i) (y₂ i)
  map_add' X Y := by
    ext i j; simp [Matrix.add_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j; simp [Matrix.smul_apply, Matrix.of_apply, Finset.mul_sum, mul_assoc]

/-- The identity superoperator. -/
abbrev idS (a : Type) : Superop a a := LinearMap.id

/-- Relabelling the basis along an equivalence `e : a ≃ b` (a unitary channel). -/
def reindexChan {a b : Type} (e : a ≃ b) : Superop a b where
  toFun X := reindex e e X
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

/-- Partial trace over the right factor, `Tr_c : L(a ⊗ c) → L(a)`. -/
def ptraceRight {a c : Type} [Fintype c] : Superop (a × c) a where
  toFun X := Matrix.of fun i j => ∑ k, X (i, k) (j, k)
  map_add' X Y := by ext; simp [Matrix.add_apply, Matrix.of_apply, Finset.sum_add_distrib]
  map_smul' c X := by ext; simp [Matrix.smul_apply, Matrix.of_apply, Finset.mul_sum]

/-- Partial trace over the left factor, `Tr_c : L(c ⊗ a) → L(a)`. -/
def ptraceLeft {a c : Type} [Fintype c] : Superop (c × a) a where
  toFun X := Matrix.of fun i j => ∑ k, X (k, i) (k, j)
  map_add' X Y := by ext; simp [Matrix.add_apply, Matrix.of_apply, Finset.sum_add_distrib]
  map_smul' c X := by ext; simp [Matrix.smul_apply, Matrix.of_apply, Finset.mul_sum]

/-- Appending a fixed operator `σ` on a new right factor: `X ↦ X ⊗ σ`. -/
def appendRight {a c : Type} (σ : Matrix c c ℂ) : Superop a (a × c) where
  toFun X := Matrix.of fun i j => X i.1 j.1 * σ i.2 j.2
  map_add' X Y := by ext; simp [Matrix.add_apply, Matrix.of_apply, add_mul]
  map_smul' c X := by ext; simp [Matrix.smul_apply, Matrix.of_apply, mul_assoc]

/-- Diamond norm `‖Φ‖⋄` (Table IV, PDF 28; [32]): the largest trace norm of `(Φ ⊗ id_R)(ρ)` over
every finite reference register `R = ℂ^k` and every state `ρ` on input ⊗ reference. The distance
between two channels is `dnorm (Λ₁ - Λ₂)`. The set is nonempty and bounded for every linear map
between finite-dimensional spaces, so the real supremum is the usual (unhalved) diamond norm. -/
def dnorm {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (Φ : Superop a b) : ℝ :=
  sSup {t : ℝ | ∃ (k : ℕ) (ρ : Matrix (a × Fin k) (a × Fin k) ℂ), IsDensity ρ ∧
    t = traceNorm (tensorMap Φ (idS (Fin k)) ρ)}

/-! ## Single-qubit Paulis and Pauli strings -/

/-- Pauli `X` on one qubit. -/
def pX : Matrix Bool Bool ℂ := fun i j => if i = j then 0 else 1
/-- Pauli `Y` on one qubit (`Y|0⟩ = i|1⟩`). -/
def pY : Matrix Bool Bool ℂ := fun i j => if i = j then 0 else if i then Complex.I else -Complex.I
/-- Pauli `Z` on one qubit. -/
def pZ : Matrix Bool Bool ℂ := fun i j => if i = j then (if i then -1 else 1) else 0
/-- Hadamard gate on one qubit. -/
def hadamard : Matrix Bool Bool ℂ :=
  fun i j => (if i && j then -1 else 1) / (Real.sqrt 2 : ℂ)

/-- Bitwise XOR `z ⊕ a`. -/
def xorB {k : ℕ} (z a : Bits k) : Bits k := fun i => xor (z i) (a i)

/-- Bitwise OR (union of supports). -/
def orB {k : ℕ} (a b : Bits k) : Bits k := fun i => a i || b i

/-- The all-zero bitstring `0^k`. -/
def zeroB (k : ℕ) : Bits k := fun _ => false

/-- Hamming weight `|a|`. -/
def weight {k : ℕ} (a : Bits k) : ℕ := (Finset.univ.filter fun i => a i = true).card

/-- Inner product of bitstrings mod 2, as the number of common ones: `a · z = ∑ᵢ aᵢ zᵢ`. -/
def dotB {k : ℕ} (a z : Bits k) : ℕ := (Finset.univ.filter fun i => a i && z i).card

/-- Sign `(-1)^{a·z}`. -/
def sgn {k : ℕ} (a z : Bits k) : ℂ := (-1 : ℂ) ^ dotB a z

/-- The `Z` string `Z^a = Z^{a₁} ⊗ ⋯ ⊗ Z^{a_k}` (Table IV, "bitstring power", PDF 29). -/
def zStr {k : ℕ} (a : Bits k) : Matrix (Bits k) (Bits k) ℂ := diagonal fun z => sgn a z

/-- The `X` string `X^a`: `X^a|z⟩ = |z ⊕ a⟩`. -/
def xStr {k : ℕ} (a : Bits k) : Matrix (Bits k) (Bits k) ℂ :=
  fun z' z => if z' = xorB z a then 1 else 0

/-- Hadamard transform `H^{⊗k}`. -/
def hadamardN (k : ℕ) : Matrix (Bits k) (Bits k) ℂ :=
  fun w w' => sgn w w' / (Real.sqrt 2 : ℂ) ^ k

/-- The state `|+⟩^{⊗k}`. -/
def plusState (k : ℕ) : Bits k → ℂ := fun _ => 1 / (Real.sqrt 2 : ℂ) ^ k

/-- A single-qubit operator `P` acting on qubit `q` of a `k`-qubit register (identity elsewhere). -/
def onQubit {k : ℕ} (q : Fin k) (P : Matrix Bool Bool ℂ) : Matrix (Bits k) (Bits k) ℂ :=
  fun z' z => if ∀ i, i ≠ q → z' i = z i then P (z' q) (z q) else 0

/-! ## Single-qubit noise channels -/

/-- Depolarizing channel `D_p(ρ) = (1-p)ρ + (p/3)(XρX + YρY + ZρZ)` (Eq. (12), PDF 7). -/
def depol (p : ℝ) : Superop Bool Bool :=
  ((1 - p : ℝ) : ℂ) • idS Bool + ((p / 3 : ℝ) : ℂ) • (conjChan pX + conjChan pY + conjChan pZ)

/-- Dephasing channel `D^Z_p(ρ) = (1-p)ρ + p ZρZ` (PDF 7). -/
def dephase (p : ℝ) : Superop Bool Bool :=
  ((1 - p : ℝ) : ℂ) • idS Bool + ((p : ℝ) : ℂ) • conjChan pZ

/-- `Φ^{⊗(n+m)}` on the oracle register `Bits n × Bits m` (index register ⊗ response register). -/
def iidOn (Φ : Superop Bool Bool) (n m : ℕ) : Superop (Bits n × Bits m) (Bits n × Bits m) :=
  tensorMap (piMap fun _ : Fin n => Φ) (piMap fun _ : Fin m => Φ)

/-! ## Exponential of a superoperator -/

/-- The matrix of a superoperator on vectorized operators, `(i,j),(k,l) ↦ L(|k⟩⟨l|)_{ij}`. -/
def supMat {a : Type} [Fintype a] [DecidableEq a] (L : Superop a a) :
    Matrix (a × a) (a × a) ℂ :=
  fun p q => L (single q.1 q.2 1) p.1 p.2

/-- The exponential `e^{L}` of a superoperator, `e^{L}(ρ) = ∑_k L^k(ρ)/k!`, computed as the matrix
exponential of its vectorized matrix. -/
def superExp {a : Type} [Fintype a] [DecidableEq a] (L : Superop a a) : Superop a a where
  toFun X := Matrix.of fun i j => ∑ k, ∑ l, NormedSpace.exp (supMat L) (i, j) (k, l) * X k l
  map_add' X Y := by ext; simp [Matrix.add_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp; ring

end OracleDistill


