-- Prove2me | Definitions.hex_50.hex_57.Def_ObfArbQC_Prelim_Quantum
-- name    : ObfArbQC_Prelim_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:09.031583+00:00
-- url     : https://prove2.me/theorems/5057a61c-ca2f-5e53-bf38-0c00f3719dab
-- title:
--   Quantum maps, norms, partial traces, Haar measures on coordinate subgroups, twirls, Π^eq, partial transpose (Section 2)
-- statement:
--   Finite-dimensional preliminaries of Section 2. An $n$-qubit register has computational basis $\{0,1\}^n$, and each $x\in\{0,1\}^n$ is identified with the integer $\mathrm{bval}(x)\in[2^n]=\{0,\dots,2^n-1\}$ whose binary representation it is (first qubit most significant). For $d\le 2^n$, $[d]$ is the set of strings with $\mathrm{bval}(x)<d$.
--
--   1. A **density operator** is a positive semidefinite matrix of unit trace; a **quantum map** $\Phi:\mathcal D_n\to\mathcal D_{n'}$ is completely positive and trace preserving, written with a finite Kraus family $\Phi(\rho)=\sum_j K_j\rho K_j^\dagger$, $\sum_j K_j^\dagger K_j=I$.
--   2. The **operator norm** is $\|A\|_{\mathsf{op}}=\max_{v\neq 0}\|Av\|/\|v\|$, the **trace norm** $\|A\|_1=\mathrm{Tr}\sqrt{A^\dagger A}$, and the (unhalved) **diamond distance** of maps $F,G:\mathcal D_n\to\mathcal D_{n'}$ is
--   $$\|F-G\|_\diamond=\max_{\rho\in\mathcal D_{2n}}\big\|(F\otimes 1_n)(\rho)-(G\otimes 1_n)(\rho)\big\|_1 .$$
--   3. $\mathrm{Tr}_{[:-n']}$ is the partial trace over all but the last $n'$ qubits, and $1^{m-n}\otimes\rho$ places $\rho$ on the last $n$ of $m$ qubits with the first $m-n$ qubits in $|1\rangle$. For an $m$-qubit operator $V$, $\Gamma_V(\rho)=\mathrm{Tr}_{[:-n']}[V(1^{m-n}\otimes\rho)V^\dagger]$.
--   4. For a set $T$ of basis states, $\mathcal U(S_0)$ with $S_0=\mathrm{span}\{|x\rangle:x\in T\}$ is the group of unitaries acting as the identity on $S_0^\perp$ (Section 2.2); its **Haar measure** $\mu^{\mathsf{Haar}}_{S_0}$ (Definition 2.3) is identified with its pushforward to the full unitary group under $U\mapsto U\oplus 1$.
--   5. The 2-wise twirls (Definition 2.5) $\mathbb E_{C\sim\mathfrak D}[C^{\otimes 2}XC^{\dagger,\otimes 2}]$ and $\mathbb E_{C\sim\mathfrak D}[C^{\dagger,\otimes 2}XC^{\otimes 2}]$; the operators $\Pi^{\mathsf{eq}}=\sum_{x\in[d]}|x,x\rangle\langle x,x|$, $\Pi^{\mathsf{sym}}$, $\Pi^{\mathsf{EPR}}$ on $\mathbb C^d\otimes\mathbb C^d$; and the partial transpose $O^{T_2}$ of Definition 2.8.
--
--   These objects are shared by every statement of the mission.
--
--   **Formalization Note** Maxima are real suprema of nonempty bounded sets. The diamond distance compares the maps on every density operator of the input register together with a reference register of the same size. Twirls are entrywise Bochner integrals of continuous bounded functions over probability measures on the unitary group.
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Section 2, pp. 11-13 (PDF 11-13): Section 2 preliminaries, Section 2.1, Definitions 2.3, 2.5, 2.8; Section 2.2 operators

import Mathlib
import Definitions.hex_2a.hex_7f.Def_QAlgorithms_Defs_Complexity
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-! # Finite-dimensional preliminaries (Section 2)

Huang, Tang, *Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom
Unitary)*, arXiv:2601.08969v2, Section 2, pp. 11-13.

An `n`-qubit register has computational basis `Bits n = {0,1}^n` (published
`QAlgorithms.Complexity.Bits`); qubit `0` is the first (leftmost) qubit. Operators are matrices
indexed by the basis, rows are outputs and columns are inputs. -/

/-- Operators on a finite register with basis `ι`. -/
abbrev Op (ι : Type*) := Matrix ι ι ℂ

/-- Operators on `n` qubits. -/
abbrev QOp (n : ℕ) := Op (Bits n)

/-- A superoperator: a map from operators on `ι` to operators on `κ`. -/
abbrev Superop (ι κ : Type*) := Op ι → Op κ

/-- The unitary group `U(ι)` of `ℂ^ι` (`U(d)` for `ι = Fin d`, `U(2^n)` for `ι = Bits n`). -/
abbrev UGrp (ι : Type) [Fintype ι] [DecidableEq ι] := Matrix.unitaryGroup ι ℂ

/-- **Binary identification** (p. 12): the integer in `[2^n]` whose `n`-bit binary representation is
`x`, the first qubit being the most significant bit. -/
def bval {n : ℕ} (x : Bits n) : ℕ := ∑ i : Fin n, if x i then 2 ^ (n - 1 - (i : ℕ)) else 0

/-- The `n`-bit binary representation of `v` (first qubit most significant); the inverse of `bval`
on `v < 2^n`. -/
def bitsOfNat (n v : ℕ) : Bits n := fun i => v.testBit (n - 1 - (i : ℕ))

/-- The set `[d] = {0, 1, …, d-1}` inside `{0,1}^n` under the binary identification: the basis
states `|x⟩` with `x ∈ [d]` span `S^⊥` in Sections 3 and 4. -/
def lowCoords (n d : ℕ) : Set (Bits n) := {x | bval x < d}

instance (n d : ℕ) : DecidablePred (· ∈ lowCoords n d) := fun x =>
  inferInstanceAs (Decidable (bval x < d))

/-- The computational basis vector `|x⟩`. -/
def ket {ι : Type*} [DecidableEq ι] (x : ι) : ι → ℂ := fun z => if z = x then 1 else 0

/-- The rank-one operator `|x⟩⟨y|`. -/
def ketbra {ι : Type*} [DecidableEq ι] (x y : ι) : Op ι := fun a b => if a = x ∧ b = y then 1 else 0

/-- A density operator (mixed state, p. 11: `D_n`): positive semidefinite with unit trace. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Op ι) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- An effect `0 ≤ E ≤ I`: the accepting operator of a binary-outcome measurement. -/
def IsEffect {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Op ι) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- An orthogonal projector. -/
def IsProjector {ι : Type*} [Fintype ι] (P : Op ι) : Prop := Pᴴ = P ∧ P * P = P

/-- Conjugation by a fixed matrix, `ρ ↦ A ρ A†` (p. 11: "the quantum map of applying an operator
`V`"). -/
def conjBy {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ) : Superop ι κ := fun ρ => A * ρ * Aᴴ

/-- **Quantum map** (p. 11): a completely positive trace-preserving map, written with a finite
Kraus family `ρ ↦ Σ_j K_j ρ K_j†` with `Σ_j K_j† K_j = I`. -/
def IsCPTP {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (Φ : Superop ι κ) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix κ ι ℂ), ∑ j, (K j)ᴴ * K j = 1 ∧
    ∀ ρ, Φ ρ = ∑ j, K j * ρ * (K j)ᴴ

/-- The adjoint of a superoperator with respect to the Hilbert-Schmidt inner product:
`Tr(X† Φ†(Y)) = Tr(Φ(X)† Y)`. For `Φ = conjBy U` it is `conjBy U†`. -/
def adjSuperop {ι κ : Type*} [Fintype κ] [DecidableEq ι] (Φ : Superop ι κ) : Superop κ ι :=
  fun Y i j => ∑ k, ∑ l, star (Φ (ketbra i j) k l) * Y k l

/-! ## Norms (Section 2.1, p. 11) -/

/-- The Euclidean norm of a vector. -/
def l2 {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-- The **operator norm** `‖A‖_op = max_{v ≠ 0} ‖Av‖/‖v‖` (p. 11), written as the supremum of
`‖Av‖` over vectors of norm at most one (a nonempty bounded set). -/
def opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) : ℝ :=
  sSup {r : ℝ | ∃ v : ι → ℂ, l2 v ≤ 1 ∧ r = l2 (A *ᵥ v)}

/-- The **trace norm** `‖A‖₁ = Tr √(A†A)` (p. 11). -/
def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Op ι) : ℝ :=
  (cfc Real.sqrt (Aᴴ * A)).trace.re

/-- `Φ ⊗ 1_R`: the superoperator `Φ` on the first factor and the identity on a reference `R`. -/
def tensorId {ι κ : Type*} (R : Type*) (Φ : Superop ι κ) : Superop (ι × R) (κ × R) :=
  fun X p q => Φ (fun i i' => X (i, p.2) (i', q.2)) p.1 q.1

/-- The **diamond distance** (p. 11), **unhalved**:
`‖F − G‖_⋄ = max_{ρ ∈ D_{2n}} ‖(F ⊗ 1_n)(ρ) − (G ⊗ 1_n)(ρ)‖₁`, the maximum over density operators of
the input register together with a reference register of the same size.

**Formalization Note** The maximum is a real `sSup`; for linear maps (all maps of this mission) the
set is nonempty and bounded. -/
def diamondDist {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F G : Superop ι κ) : ℝ :=
  sSup {r : ℝ | ∃ ρ : Op (ι × ι), IsDensity ρ ∧
    r = traceNorm (tensorId ι F ρ - tensorId ι G ρ)}

/-! ## Registers of qubits -/

/-- The equivalence `{0,1}^{a+b} ≃ {0,1}^a × {0,1}^b` (first `a` qubits, then the last `b`). -/
def splitBits (a b : ℕ) : Bits (a + b) ≃ Bits a × Bits b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool)

/-- `A ⊗ B` for an operator `A` on the first `a` qubits and `B` on the last `b` qubits. -/
def kronBits {a b : ℕ} (A : QOp a) (B : QOp b) : QOp (a + b) :=
  Matrix.reindex (splitBits a b).symm (splitBits a b).symm (A ⊗ₖ B)

/-- `U ⊗ I_b` as an element of the unitary group: `U` on the first `a` qubits, the identity on the
last `b`. -/
def kronIdU {a : ℕ} (b : ℕ) (U : UGrp (Bits a)) : UGrp (Bits (a + b)) :=
  ⟨kronBits (U : QOp a) (1 : QOp b), by
    rw [Matrix.mem_unitaryGroup_iff']
    have hU : star (U : QOp a) * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    simp only [kronBits, Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    simp [← Matrix.star_eq_conjTranspose, hU]⟩

/-- The last `j` bits of an `m`-bit string (bits beyond the string read `0`). -/
def lastBits {m : ℕ} (j : ℕ) (z : Bits m) : Bits j :=
  fun t => if h : m - j + (t : ℕ) < m then z ⟨m - j + t, h⟩ else false

/-- The first `k` bits of an `m`-bit string (bits beyond the string read `0`). -/
def firstBits {m : ℕ} (k : ℕ) (z : Bits m) : Bits k :=
  fun t => if h : (t : ℕ) < m then z ⟨t, h⟩ else false

/-- The `m`-bit string with first `m − j` bits `u` and last `j` bits `v` (for `j ≤ m`). -/
def joinLast {m : ℕ} (j : ℕ) (u : Bits (m - j)) (v : Bits j) : Bits m :=
  fun i => if h : (i : ℕ) < m - j then u ⟨i, h⟩ else v ⟨i - (m - j), by omega⟩

/-- The **partial trace** `Tr_{[:-j]}` over all but the last `j` qubits of an `m`-qubit operator
(p. 11). -/
def ptraceLast {m : ℕ} (j : ℕ) (ρ : QOp m) : QOp j :=
  fun v v' => ∑ u : Bits (m - j), ρ (joinLast j u v) (joinLast j u v')

/-- `1^{m−n} ⊗ ρ`: the `n`-qubit operator `ρ` on the last `n` of `m` qubits, the first `m − n`
qubits in `|1⟩` (the ancilla convention of Definition 4.1, p. 25). -/
def ancOnes {n : ℕ} (m : ℕ) (ρ : QOp n) : QOp m :=
  fun z z' =>
    if (∀ i : Fin m, (i : ℕ) < m - n → z i = true) ∧ (∀ i : Fin m, (i : ℕ) < m - n → z' i = true)
    then ρ (lastBits n z) (lastBits n z') else 0

/-- `Γ_V(ρ) = Tr_{[:-n']}[V (1^{m−n} ⊗ ρ) V†]`: the map computed by an `m`-qubit operator `V` with
the first `m − n` qubits initialized to `|1⟩`, keeping the last `n'` qubits (Definitions 4.1 and
4.7, pp. 25, 29). -/
def extMap (m n n' : ℕ) (V : QOp m) : Superop (Bits n) (Bits n') :=
  fun ρ => ptraceLast n' (V * ancOnes m ρ * Vᴴ)

/-! ## Haar measures on coordinate subgroups (Section 2.2, p. 12) -/

/-- `U ∈ U(S₀)` for the coordinate subspace `S₀ = span{|x⟩ : x ∈ T}` (p. 12): `U` acts as the
identity on `S₀^⊥ = span{|x⟩ : x ∉ T}`. -/
def IsCoordUnitary {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) (U : UGrp ι) : Prop :=
  ∀ x, x ∉ T → (U : Op ι) *ᵥ ket x = ket x

/-- The block matrix `U ⊕ 1`: `U` on `span{|x⟩ : x ∈ T}`, the identity on the complement. -/
def blockMat {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (U : Matrix T T ℂ) : Op ι :=
  Matrix.reindex (Equiv.sumCompl (· ∈ T)) (Equiv.sumCompl (· ∈ T))
    (Matrix.fromBlocks U 0 0 (1 : Matrix {x // ¬ x ∈ T} {x // ¬ x ∈ T} ℂ))

theorem blockMat_mem {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (U : UGrp T) : blockMat T (U : Matrix T T ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hU : star (U : Matrix T T ℂ) * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  simp only [blockMat, Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  simp [← Matrix.star_eq_conjTranspose, hU, Matrix.fromBlocks_one]

/-- The inclusion `U(S₀) ≅ U(|T|) ↪ U(ι)` of p. 12, `U ↦ U ⊕ 1`. -/
def embedU {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (U : UGrp T) : UGrp ι :=
  ⟨blockMat T U, blockMat_mem T U⟩

theorem embedU_continuous {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι)
    [DecidablePred (· ∈ T)] : Continuous (embedU T) := by
  unfold embedU blockMat
  fun_prop

/-- **Definition 2.3** (p. 12): the Haar measure `μ^Haar_{S₀}` of `U(S₀)` for the coordinate subspace
`S₀ = span{|x⟩ : x ∈ T}`, identified with its pushforward to `U(ι)` under the inclusion
`U(S₀) ↪ U(ι)`: the pushforward of the normalized Haar measure of `U(|T|)` (published `haarU`)
under `U ↦ U ⊕ 1`. For `T = ι` it is the Haar measure `μ^Haar` of `U(ι)` itself. -/
def haarOn {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)] :
    Measure (UGrp ι) :=
  (haarU T).map (embedU T)

/-! ## Twirls and the operators of Section 2.2 (pp. 12-13) -/

/-- **Definition 2.5** (p. 12) for `t = 2`: the 2-wise twirl
`E_{C∼D} C^{⊗2} X C^{†,⊗2}` of `X` over a distribution `D` on `U(ι)`, entrywise. -/
def twirlFwd {ι : Type} [Fintype ι] [DecidableEq ι] (D : Measure (UGrp ι)) (X : Op (ι × ι)) :
    Op (ι × ι) :=
  fun p q => ∫ C : UGrp ι, (((C : Op ι) ⊗ₖ (C : Op ι)) * X * ((C : Op ι) ⊗ₖ (C : Op ι))ᴴ) p q ∂D

/-- The inverse 2-wise twirl `E_{C∼D} C^{†,⊗2} X C^{⊗2}`, entrywise. -/
def twirlInv {ι : Type} [Fintype ι] [DecidableEq ι] (D : Measure (UGrp ι)) (X : Op (ι × ι)) :
    Op (ι × ι) :=
  fun p q => ∫ C : UGrp ι, (((C : Op ι) ⊗ₖ (C : Op ι))ᴴ * X * ((C : Op ι) ⊗ₖ (C : Op ι))) p q ∂D

/-- `Π^eq = Σ_{x ∈ [d]} |x, x⟩⟨x, x|` on `ℂ^d ⊗ ℂ^d` (p. 13). -/
def piEq (d : ℕ) : Op (Fin d × Fin d) := fun p q => if p = q ∧ p.1 = p.2 then 1 else 0

/-- `Π^sym`, the projector onto the symmetric subspace of `ℂ^d ⊗ ℂ^d` (p. 13):
`Π^eq + Σ_{x>y} (|x,y⟩+|y,x⟩)(⟨x,y|+⟨y,x|)/2 = (I + SWAP)/2`. -/
def piSym (d : ℕ) : Op (Fin d × Fin d) :=
  fun p q => ((if p = q then 1 else 0) + (if p = (q.2, q.1) then 1 else 0)) / 2

/-- `Π^EPR = (d^{-1/2} Σ_x |x, x⟩)(d^{-1/2} Σ_y ⟨y, y|)` (p. 13). -/
def piEPR (d : ℕ) : Op (Fin d × Fin d) := fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 / (d : ℂ) else 0

/-- **Definition 2.8** (p. 13): the partial transpose on the second factor,
`(Σ a_{xyzw} |x⟩⟨y| ⊗ |z⟩⟨w|)^{T₂} = Σ a_{xyzw} |x⟩⟨y| ⊗ |w⟩⟨z|`. -/
def partialTranspose2 {ι : Type*} (O : Op (ι × ι)) : Op (ι × ι) :=
  fun p q => O (p.1, q.2) (q.1, p.2)

end ObfArbQC


