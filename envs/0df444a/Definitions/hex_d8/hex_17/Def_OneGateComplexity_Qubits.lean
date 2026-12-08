-- Prove2me | Definitions.hex_d8.hex_17.Def_OneGateComplexity_Qubits
-- name    : OneGateComplexity_Qubits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:28.840437+00:00
-- url     : https://prove2.me/theorems/d81735f8-31ba-5525-a8d0-f02674a54851
-- title:
--   Qubits, $\tau$, $d_2$, operator norm, Pauli strings and operators on $\mathfrak g_n$
-- statement:
--   For $n$ qubits, $N=2^n$, the computational basis of $(\mathbb C^2)^{\otimes n}$ is indexed by $\{0,1\}^n$, $\mathrm{Mat}(N,\mathbb C)$ carries the normalized inner product $\langle A|B\rangle=\tau(A^\dagger B)=\frac1N\operatorname{tr}A^\dagger B$, $\|A\|_2=\langle A|A\rangle^{1/2}$, and $d_2(U,V)=\|U-V\|_2$ is the normalized Hilbert–Schmidt distance. $\|A\|_{\mathrm{op}}$ is the operator norm on $\mathbb C^N$ (or $\mathbb R^N$ for real matrices). $D=N^2-1=4^n-1$.
--
--   The Pauli strings are $\{I,X,Y,Z\}^{\otimes n}$; the nonidentity ones $\mathfrak p^\circ_n$ ($|\mathfrak p^\circ_n|=D$) form an orthonormal basis of $\mathfrak g_n=\{A: A=A^\dagger,\ \operatorname{tr}A=0\}$, a real Hilbert space of dimension $D$ (eq. (2.1)). An element $A\in\mathfrak g_n$ is represented by its coordinates $\langle P|A\rangle=\tau(PA)$, $P\in\mathfrak p^\circ_n$; a real-linear operator on $\mathfrak g_n$ by its real $D\times D$ matrix in this basis. Then $\mathrm{Tr}$ is the matrix trace, $I_{\mathfrak g_n}$ the identity matrix, the Loewner order $A\preceq B$ means $B-A$ is positive semidefinite, $|X\rangle\langle X|$ is the rank-one map $Y\mapsto\langle X|Y\rangle X$, and $\mathrm{Ad}_U(A)=UAU^\dagger$. The frame operator of vectors $X_1,\dots,X_T$ with selectors $a_j\in\{0,1\}$ is $S=\sum_j a_j|X_j\rangle\langle X_j|$ and $K=\operatorname{Tr}S=\sum_j a_j$. Expectations and conditional expectations of operator-valued random variables are taken entrywise. The angle torus is $\mathbb T=\mathbb R/2\pi\mathbb Z$ with its normalized Haar (uniform) measure. $\mathrm{prefixProd}\,f\,\omega\,j=f(\omega_{j-1})\cdots f(\omega_0)$ is the ordered product of the first $j$ steps of a path, latest on the left.
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Section 2.1, pp. 3–4

import Mathlib

open Matrix MeasureTheory

namespace OneGateComplexity

/-!
# Qubits, the normalized trace, `d₂`, the operator norm, Pauli strings and operators on `g_n`

Zhi Li, *One Gate at a Time: Complexity Growth in Random Quantum Circuits*, arXiv:2609.17457v1,
Section 2.1 (pp. 3–4).

* `n` qubits: the computational basis of `(ℂ²)^{⊗n}` is `Idx n = Fin n → Fin 2`, so `N = 2^n`
  and `Mat n` is `Mat(N, ℂ)`; `UN n` is `U(N)`.
* `τ(A) = (1/N) tr A`, `⟨A|B⟩ = τ(A†B)`, `‖A‖₂ = ⟨A|A⟩^{1/2}`, `d₂(U,V) = ‖U − V‖₂`.
* `‖·‖_op` is the operator norm on `ℂ^N` (Euclidean norm), via `Matrix.toEuclideanCLM`.
* Pauli strings `{I,X,Y,Z}^{⊗n}` are `Fin n → Fin 4` (`0 = I, 1 = X, 2 = Y, 3 = Z`); the
  nonidentity ones `p°_n` are `NIPauli n`, `|p°_n| = D = 4^n − 1`.
* `g_n` (traceless Hermitian matrices, a real Hilbert space of dimension `D` with the inherited
  inner product) is represented in its orthonormal basis `p°_n` (eq. (2.1)): `A ∈ g_n` has
  coordinates `coord A P = ⟨P|A⟩ = τ(P A)` (real on `g_n`), a real-linear operator on `g_n` is a
  real `D × D` matrix `GOp n` indexed by `p°_n`, `Tr` is `Matrix.trace`, `I_{g_n}` is `1`, the
  Loewner order `A ⪯ B` is `(B − A).PosSemidef`, `|X⟩⟨X|` is `vecMulVec (coord X) (coord X)` and
  `Ad_U` (`A ↦ U A U†`) is `adOp U`.
-/

/-- Computational basis of `n` qubits `(ℂ²)^{⊗n}`: `N = 2^n` basis states. -/
abbrev Idx (n : ℕ) := Fin n → Fin 2

/-- `Mat(N, ℂ)`, `N = 2^n`. -/
abbrev Mat (n : ℕ) := Matrix (Idx n) (Idx n) ℂ

/-- The unitary group `U(N)`, `N = 2^n`. -/
abbrev UN (n : ℕ) := Matrix.unitaryGroup (Idx n) ℂ

/-- `D = N² − 1 = 4^n − 1 = dim_ℝ g_n` (no truncation: `4^n ≥ 1`). -/
def Ddim (n : ℕ) : ℕ := 4 ^ n - 1

/-- The normalized trace `τ(A) = (1/N) tr A`, `N = 2^n`. -/
noncomputable def tau {n : ℕ} (A : Mat n) : ℂ := ((2 : ℂ) ^ n)⁻¹ * A.trace

/-- The normalized Hilbert–Schmidt norm `‖A‖₂ = τ(A†A)^{1/2}`. -/
noncomputable def hsNorm {n : ℕ} (A : Mat n) : ℝ := Real.sqrt (tau (Aᴴ * A)).re

/-- The normalized Hilbert–Schmidt distance `d₂(U, V) = ‖U − V‖₂`. -/
noncomputable def d2 {n : ℕ} (U V : Mat n) : ℝ := hsNorm (U - V)

/-- The operator norm `‖A‖_op` of a square matrix acting on Euclidean space `𝕜^ι`
(`𝕜 = ℂ` for unitaries, `𝕜 = ℝ` for orthogonal matrices). -/
noncomputable def opNorm {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖

/-- The angle torus `𝕋 = ℝ/(2πℤ)`. -/
abbrev Angle := AddCircle (2 * Real.pi)

instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The uniform (normalized Haar) probability measure on `𝕋 = ℝ/(2πℤ)`. -/
noncomputable def angleUnif : Measure Angle := AddCircle.haarAddCircle

/-- Single-qubit Pauli matrices: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Pauli strings `{I, X, Y, Z}^{⊗n}`; the identity string is `0`. -/
abbrev PauliStr (n : ℕ) := Fin n → Fin 4

/-- The nonidentity Pauli strings `p°_n = {I,X,Y,Z}^{⊗n} \ {I^{⊗n}}`, `|p°_n| = D`. -/
abbrev NIPauli (n : ℕ) := {p : PauliStr n // p ≠ 0}

/-- The `N × N` matrix of a Pauli string, `P = σ_{p 0} ⊗ ⋯ ⊗ σ_{p (n−1)}`. -/
noncomputable def pauliMat {n : ℕ} (p : PauliStr n) : Mat n :=
  fun x y => ∏ k, pauli1 (p k) (x k) (y k)

/-- Real-linear operators on `g_n`, written in the orthonormal basis `p°_n` of `g_n` (eq. (2.1)):
real `D × D` matrices indexed by the nonidentity Pauli strings. -/
abbrev GOp (n : ℕ) := Matrix (NIPauli n) (NIPauli n) ℝ

/-- Coordinates of `A` in the orthonormal basis `p°_n` of `g_n`: `coord A P = Re ⟨P|A⟩ = Re τ(P A)`
(for `A ∈ g_n` the inner product `τ(P A)` is real and `A = Σ_P (coord A P) P`). -/
noncomputable def coord {n : ℕ} (A : Mat n) : NIPauli n → ℝ :=
  fun P => (tau (pauliMat P.1 * A)).re

/-- The rank-one operator `|X⟩⟨X| : Y ↦ ⟨X|Y⟩ X` on `g_n`, in the Pauli basis. -/
noncomputable def rankOne {n : ℕ} (X : Mat n) : GOp n :=
  Matrix.vecMulVec (coord X) (coord X)

/-- `Ad_U : A ↦ U A U†` on `g_n` (for unitary `U`), in the Pauli basis:
`(adOp U) P Q = ⟨P | U Q U†⟩`. -/
noncomputable def adOp {n : ℕ} (U : Mat n) : GOp n :=
  fun P Q => (tau (pauliMat P.1 * (U * pauliMat Q.1 * Uᴴ))).re

/-- The Loewner order `A ⪯ B` on (self-adjoint) operators on `g_n`: `B − A` is positive
semidefinite. -/
def loewnerLE {n : ℕ} (A B : GOp n) : Prop := (B - A).PosSemidef

/-- The frame operator `S = Σ_j a_j |X_j⟩⟨X_j|` of the selected vectors (`a_j ∈ {0,1}` as a
`Bool`). -/
noncomputable def frameOp {n T : ℕ} (a : Fin T → Bool) (X : Fin T → Mat n) : GOp n :=
  ∑ j, if a j then rankOne (X j) else 0

/-- `K = Tr S = Σ_j a_j ∈ ℕ`, the number of selected indices. -/
def selCount {T : ℕ} (a : Fin T → Bool) : ℕ := ∑ j, if a j then 1 else 0

/-- Expectation of an operator-valued random variable, taken entrywise (Bochner integrals). -/
noncomputable def expectOp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → GOp n) : GOp n :=
  fun P Q => ∫ ω, F ω P Q ∂μ

/-- Conditional expectation `E[F | m]` of an operator-valued random variable given a sub-σ-algebra
`m` of the ambient σ-algebra `m₀`, taken entrywise. -/
noncomputable def condExpOp {n : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : @Measure Ω m₀)
    (m : MeasurableSpace Ω) (F : Ω → GOp n) : Ω → GOp n :=
  fun ω P Q => @condExp Ω ℝ m m₀ _ _ μ (fun ω' => F ω' P Q) ω

/-- Ordered product of the first `j` step matrices of a path `ω`, latest on the left:
`prefixProd f ω j = f(ω_{j−1}) ⋯ f(ω_0)` (0-based; steps beyond the path length are `1`).
With the paper's 1-based indexing this is `U_{<j+1}`, and `prefixProd f ω T` is the full product
`G_T ⋯ G_1`. -/
def prefixProd {R : Type*} [Semiring R] {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    (f : α → Matrix ι ι R) {T : ℕ} (ω : Fin T → α) : ℕ → Matrix ι ι R
  | 0 => 1
  | j + 1 => (if h : j < T then f (ω ⟨j, h⟩) else 1) * prefixProd f ω j

end OneGateComplexity


