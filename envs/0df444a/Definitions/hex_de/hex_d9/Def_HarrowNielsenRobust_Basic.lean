-- Prove2me | Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic
-- name    : HarrowNielsenRobust_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:37.286834+00:00
-- url     : https://prove2.me/theorems/ded9d08c-e546-5940-963f-7c354c30d14d
-- title:
--   Quantum operations, separability of operators and operations, separability-preserving gates, $\rho(\mathcal E)$, operator-Schmidt coefficients, norms and generalized-inverse spectra
-- statement:
--   Systems are finite-dimensional: $A=\mathbb C^{d_A}$, $B=\mathbb C^{d_B}$ (basis indexed by finite types), operators on $AB$ are $d_Ad_B\times d_Ad_B$ complex matrices.
--
--   - A **density matrix** is PSD with trace one. A **quantum operation** is a completely positive linear map on operators; a **quantum gate** (channel) is a trace-preserving quantum operation. For an operator $K$, $\mathrm{Ad}\,K(\rho)=K\rho K^\dagger$ (for a unitary $U$, the gate $U(\rho)$).
--   - The **completely depolarizing channel** $\mathcal D(\rho)=\operatorname{tr}(\rho)\,I/(d_Ad_B)$ ($=\mathcal D\otimes\mathcal D$); $(\mathcal D\otimes\mathcal I)(\rho)=I/d_A\otimes\operatorname{tr}_A\rho$ and $(\mathcal I\otimes\mathcal D)(\rho)=\operatorname{tr}_B\rho\otimes I/d_B$.
--   - A PSD operator $X$ on $C\otimes D$ is **separable for the $C:D$ cut** if $X=\sum_j P_j\otimes Q_j$ with finitely many PSD $P_j,Q_j$ (Eq. (15) with nonnegative weights); a separable state is a separable density matrix. For a multipartite system $\bigotimes_i\mathbb C^{c_i}$, separability for the cut $1:2:\dots:k$ is $X=\sum_j\bigotimes_iP_{j,i}$, $P_{j,i}\succeq0$.
--   - A linear map $\mathcal E$ on $AB$ is **separable** (Eq. (14)) if $\mathcal E(\rho)=\sum_j(A_j\otimes B_j)\rho(A_j\otimes B_j)^\dagger$ for finitely many $A_j,B_j$; multipartite: $\mathcal E(\rho)=\sum_j(\bigotimes_iK_{j,i})\rho(\bigotimes_iK_{j,i})^\dagger$.
--   - **SP** (p. 7): gates $\mathcal E$ such that $\mathcal E(\rho)$ is separable for every separable state $\rho$ (bipartite $A:B$, or multipartite).
--   - $\mathcal E_{AB}\otimes\mathcal I_{A'B'}$ is written on $(AA')\otimes(BB')$.
--   - $|\alpha\rangle=\sum_j|j\rangle_{R_A}|j\rangle_A/\sqrt{d_A}$, $|\beta\rangle=\sum_j|j\rangle_B|j\rangle_{R_B}/\sqrt{d_B}$ and $\rho(\mathcal E)=(\mathcal I_{R_A}\otimes\mathcal E\otimes\mathcal I_{R_B})(|\alpha\rangle\langle\alpha|\otimes|\beta\rangle\langle\beta|)$ (Eq. (5)) on $R_AA\otimes BR_B$; $\operatorname{tr}_{AB}$ maps it to an operator on $R_AR_B$.
--   - The **operator-Schmidt coefficients** $q_1\ge q_2\ge\dots\ge0$ of $Q$ (Eq. (1)) are the singular values of the coefficient matrix $M$ of $Q=\sum_{jk}M_{jk}C_j\otimes D_k$ in the matrix-unit bases (p. 2), in decreasing order and padded with zeros; the **Schmidt coefficients** of a vector $\psi$ of $AB$ are the singular values of its coefficient matrix, likewise. $|\psi\rangle\langle\psi|$ is the projector of a vector, a unit vector has $\sum|\psi_i|^2=1$.
--   - $\|M\|=\max_{\|\psi\|=1}\|M\psi\|$ (operator norm), $\operatorname{tr}|X|$ the trace norm, $D(\rho,\sigma)=\operatorname{tr}|\rho-\sigma|/2$ (trace distance), $D(r,s)=\sum_y|r(y)-s(y)|/2$ ($L_1$ distance).
--   - The support of $\rho$ is its range; $\rho^{-1/2}$ is the generalized inverse square root (inverting on the support); $\lambda_1(\rho^{-1}\sigma)$ is computed as the largest eigenvalue of $\rho^{-1/2}\sigma\rho^{-1/2}$, which has the same nonzero spectrum as $\rho^{-1}\sigma$.
--
--   **Formalization Note** Linear maps and the CP/TP predicates are the published `MatrixMap`, `IsCompletelyPositive`, `IsTracePreserving`. $\rho(\mathcal E)$ is indexed by $((r,x),(y,s))\in(a\times a)\times(b\times b)$ so that the product structure is the $R_AA:BR_B$ cut. Sorted eigenvalues use Mathlib's `eigenvalues₀` (antitone). `opNorm` is the norm of `Matrix.toEuclideanCLM M`. `lamMax`/`pinvSqrt` return 0 on non-Hermitian arguments (never used).
-- source:
--   arXiv:quant-ph/0301108v1, Sec. II (Eqs. (1)-(7), p. 2), Sec. III A (Eqs. (14)-(15), p. 3), Sec. III C (p. 7), Sec. III B (p. 4), Theorem 8 (p. 13)

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled

set_option autoImplicit false

open Matrix ComplexOrder Kronecker

/-!
Finite-dimensional operators, quantum operations and separability (Harrow–Nielsen,
*How robust is a quantum gate in the presence of noise?*, arXiv:quant-ph/0301108v1,
Secs. II–III, pp. 2–4).

A system with orthonormal basis indexed by a finite type `a` is `ℂ^a`; its operators are
`Matrix a a ℂ`. The composite system `AB` is the index type `a × b`. A linear map between
operator spaces is the published `MatrixMap` (`Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ`), a *quantum
operation* is a completely positive one (footnote [35]) and a *quantum gate* a trace-preserving
quantum operation (p. 4), via the published predicates `MatrixMap.IsCompletelyPositive` and
`MatrixMap.IsTracePreserving`.
-/

namespace HarrowNielsenRobust

/-- A density matrix (quantum state): positive semidefinite with trace one. -/
def IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A quantum operation (footnote [35]): a completely positive linear map. -/
def IsQOp {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] (E : MatrixMap n m ℂ) : Prop :=
  E.IsCompletelyPositive

/-- A quantum gate / channel (p. 4): a completely positive trace-preserving linear map. -/
def IsChannel {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] (E : MatrixMap n m ℂ) :
    Prop :=
  E.IsCompletelyPositive ∧ E.IsTracePreserving

/-- The quantum operation `Ad K : ρ ↦ K ρ K†` of an operator `K` (for a unitary `U`, the gate
`U(ρ) = U ρ U†`). -/
def adU {n m : Type*} [Fintype n] (K : Matrix m n ℂ) : MatrixMap n m ℂ where
  toFun X := K * X * Kᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

/-- The completely depolarizing channel `D(ρ) = tr(ρ) I/d` of the system `ℂ^n` (p. 9); on `AB`
this is `D(ρ) = tr(ρ) I/(d_A d_B)`, and it equals `D ⊗ D`. -/
noncomputable def depol (n : Type*) [Fintype n] [DecidableEq n] : MatrixMap n n ℂ where
  toFun X := (X.trace / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ)
  map_add' X Y := by rw [Matrix.trace_add, add_div, add_smul]
  map_smul' c X := by rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, RingHom.id_apply,
    smul_smul]

/-- `D ⊗ I` on `AB` (p. 11): depolarize `A`, `(D ⊗ I)(ρ) = I/d_A ⊗ tr_A ρ`. -/
noncomputable def depolA (a b : Type*) [Fintype a] [DecidableEq a] :
    MatrixMap (a × b) (a × b) ℂ where
  toFun X := Matrix.of fun p q =>
    if p.1 = q.1 then (∑ z, X (z, p.2) (z, q.2)) / (Fintype.card a : ℂ) else 0
  map_add' X Y := by
    ext p q; by_cases h : p.1 = q.1 <;> simp [h, Finset.sum_add_distrib, add_div]
  map_smul' c X := by
    ext p q; by_cases h : p.1 = q.1 <;> simp [h, ← Finset.mul_sum, mul_div_assoc]

/-- `I ⊗ D` on `AB` (p. 11): depolarize `B`, `(I ⊗ D)(ρ) = tr_B ρ ⊗ I/d_B`. -/
noncomputable def depolB (a b : Type*) [Fintype b] [DecidableEq b] :
    MatrixMap (a × b) (a × b) ℂ where
  toFun X := Matrix.of fun p q =>
    if p.2 = q.2 then (∑ z, X (p.1, z) (q.1, z)) / (Fintype.card b : ℂ) else 0
  map_add' X Y := by
    ext p q; by_cases h : p.2 = q.2 <;> simp [h, Finset.sum_add_distrib, add_div]
  map_smul' c X := by
    ext p q; by_cases h : p.2 = q.2 <;> simp [h, ← Finset.mul_sum, mul_div_assoc]

/-! ### Separability of operators and of quantum operations (p. 3) -/

/-- A positive semidefinite operator on `C ⊗ D` is *separable with respect to the `C : D` cut*:
a finite sum of tensor products of positive semidefinite operators, `X = ∑_j P_j ⊗ Q_j` (Eq. (15)
with nonnegative weights absorbed; for a density matrix this is a convex combination of product
states). The empty sum is allowed (`X = 0`). -/
def IsSepOp {c d : Type*} (X : Matrix (c × d) (c × d) ℂ) : Prop :=
  ∃ (N : ℕ) (P : Fin N → Matrix c c ℂ) (Q : Fin N → Matrix d d ℂ),
    (∀ j, (P j).PosSemidef ∧ (Q j).PosSemidef) ∧ X = ∑ j, P j ⊗ₖ Q j

/-- A separable state with respect to the `C : D` cut (p. 3). -/
def IsSepState {c d : Type*} [Fintype c] [Fintype d] (X : Matrix (c × d) (c × d) ℂ) : Prop :=
  IsDensity X ∧ IsSepOp X

/-- The tensor product `⊗_i K_i` of a family of (possibly rectangular) operators on the parties
`i : ι` of a multipartite system `⊗_i ℂ^{c i}` (the pi index type). -/
def piKronMat {ι : Type*} [Fintype ι] {c c' : ι → Type*} (K : ∀ i, Matrix (c' i) (c i) ℂ) :
    Matrix (∀ i, c' i) (∀ i, c i) ℂ :=
  fun x y => ∏ i, K i (x i) (y i)

/-- A positive semidefinite operator of the multipartite system `⊗_i ℂ^{c i}` is *separable with
respect to the cut `1 : 2 : … : k`* (each party its own subsystem, p. 3 and p. 8):
`X = ∑_j ⊗_i P_{j,i}` with every `P_{j,i}` positive semidefinite. -/
def IsSepOpMulti {ι : Type*} [Fintype ι] {c : ι → Type*} (X : Matrix (∀ i, c i) (∀ i, c i) ℂ) :
    Prop :=
  ∃ (N : ℕ) (P : Fin N → ∀ i, Matrix (c i) (c i) ℂ),
    (∀ j i, (P j i).PosSemidef) ∧ X = ∑ j, piKronMat (P j)

/-- A quantum operation on `AB` (or from `AB` to `A'B'`) is *separable* (Eq. (14)) if it has an
operator-sum representation `E(ρ) = ∑_j (A_j ⊗ B_j) ρ (A_j ⊗ B_j)†` with finitely many terms.
The definition applies to every linear map (a map of this form is automatically completely
positive), in particular to non-trace-preserving maps such as `E + t F`. -/
def IsSeparableOp {a b a' b' : Type*} [Fintype a] [Fintype b]
    (E : MatrixMap (a × b) (a' × b') ℂ) : Prop :=
  ∃ (N : ℕ) (K : Fin N → Matrix a' a ℂ) (L : Fin N → Matrix b' b ℂ),
    ∀ X, E X = ∑ j, (K j ⊗ₖ L j) * X * (K j ⊗ₖ L j)ᴴ

/-- A quantum operation on the multipartite system `⊗_i ℂ^{c i}` is *separable with respect to
`1 : 2 : … : k`*: `E(ρ) = ∑_j (⊗_i K_{j,i}) ρ (⊗_i K_{j,i})†`. -/
def IsSeparableOpMulti {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → Type*} [∀ i, Fintype (c i)]
    (E : MatrixMap (∀ i, c i) (∀ i, c i) ℂ) : Prop :=
  ∃ (N : ℕ) (K : Fin N → ∀ i, Matrix (c i) (c i) ℂ),
    ∀ X, E X = ∑ j, piKronMat (K j) * X * (piKronMat (K j))ᴴ

/-- *Separability-preserving* gates `SP` for the `A : B` cut (p. 7): gates `E` such that `E(ρ)` is
separable for every separable state `ρ`. -/
def IsSP {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E : MatrixMap (a × b) (a × b) ℂ) : Prop :=
  IsChannel E ∧ ∀ ρ, IsSepState ρ → IsSepOp (E ρ)

/-- Separability-preserving gates of a multipartite system for the cut `1 : 2 : … : k` (p. 7). -/
def IsSPMulti {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → Type*} [∀ i, Fintype (c i)]
    [∀ i, DecidableEq (c i)] (E : MatrixMap (∀ i, c i) (∀ i, c i) ℂ) : Prop :=
  IsChannel E ∧ ∀ ρ, IsDensity ρ → IsSepOpMulti ρ → IsSepOpMulti (E ρ)

/-- The block of an operator on `(A A') ⊗ (B B')` for fixed ancilla row index `(p.1.2, p.2.2)` and
column index `(q.1.2, q.2.2)`, as an operator on `AB`. -/
def block {a b a' b' : Type*} (X : Matrix ((a × a') × (b × b')) ((a × a') × (b × b')) ℂ)
    (p q : (a × a') × (b × b')) : Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun u v => X ((u.1, p.1.2), (u.2, p.2.2)) ((v.1, q.1.2), (v.2, q.2.2))

/-- The extension `E_{AB} ⊗ I_{A'B'}` of a map on `AB` by the identity on ancillas `A'B'`,
written on `(A A') ⊗ (B B')` (index `((x, x'), (y, y'))`): each ancilla block of the input is
mapped by `E`. -/
def extendOp {a b a' b' : Type*} (E : MatrixMap (a × b) (a × b) ℂ) :
    MatrixMap ((a × a') × (b × b')) ((a × a') × (b × b')) ℂ where
  toFun X := Matrix.of fun p q => E (block X p q) (p.1.1, p.2.1) (q.1.1, q.2.1)
  map_add' X Y := by
    ext p q
    have h : block (X + Y) p q = block X p q + block Y p q := by ext u v; simp [block]
    simp [h]
  map_smul' c X := by
    ext p q
    have h : block (c • X) p q = c • block X p q := by ext u v; simp [block]
    simp [h]

/-! ### The state `ρ(E)` (Eqs. (3)–(5), p. 2) -/

/-- `ρ(E) = (I_{R_A} ⊗ E_{AB} ⊗ I_{R_B})(|α⟩⟨α| ⊗ |β⟩⟨β|)` (Eq. (5)), with the normalized maximally
entangled states `|α⟩ = ∑_j |j⟩_{R_A}|j⟩_A/√d_A` and `|β⟩ = ∑_j |j⟩_B|j⟩_{R_B}/√d_B` (Eqs. (3),
(4)). It is an operator on `R_A A B R_B`, written on `(R_A × A) × (B × R_B)` so that the product
structure is the `R_A A : B R_B` cut: the entry at `((r, x), (y, s))`, `((r', x'), (y', s'))` is
`E(|r s⟩⟨r' s'|)_{(x,y),(x',y')} / (d_A d_B)`. -/
noncomputable def choi {a b : Type*} [DecidableEq a] [DecidableEq b] [Fintype a] [Fintype b]
    (E : MatrixMap (a × b) (a × b) ℂ) : Matrix ((a × a) × (b × b)) ((a × a) × (b × b)) ℂ :=
  fun p q => E (Matrix.single (p.1.1, p.2.2) (q.1.1, q.2.2) 1) (p.1.2, p.2.1) (q.1.2, q.2.1) /
    ((Fintype.card a : ℂ) * (Fintype.card b : ℂ))

/-- `tr_{AB} σ` for an operator `σ` on `(R_A × A) × (B × R_B)`, as an operator on `R_A R_B`
(index `(r, s)`). -/
def ptraceAB {a b : Type*} [Fintype a] [Fintype b]
    (σ : Matrix ((a × a) × (b × b)) ((a × a) × (b × b)) ℂ) : Matrix (a × b) (a × b) ℂ :=
  fun p q => ∑ x, ∑ y, σ ((p.1, x), (y, p.2)) ((q.1, x), (y, q.2))

/-! ### Schmidt coefficients (Sec. II, p. 2) -/

/-- The singular values of a matrix `M`, in decreasing order, padded with zeros: `singVals M j` is
the `(j+1)`-st largest singular value (`√` of the `(j+1)`-st largest eigenvalue of `M M†`) for
`j < card m`, and `0` beyond. -/
noncomputable def singVals {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (M : Matrix m n ℂ) : ℕ → ℝ :=
  fun j => if h : j < Fintype.card m then
    Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ ⟨j, h⟩) else 0

/-- The realignment of an operator `Q` on `AB`: the coefficient matrix `M` with
`Q = ∑_{jk} M_{jk} C_j ⊗ D_k` for the matrix-unit operator bases `C_{(i,i')} = |i⟩⟨i'|`,
`D_{(k,k')} = |k⟩⟨k'|` (p. 2). -/
def realign {a b : Type*} (Q : Matrix (a × b) (a × b) ℂ) : Matrix (a × a) (b × b) ℂ :=
  fun i k => Q (i.1, k.1) (i.2, k.2)

/-- The operator-Schmidt coefficients `q_1 ≥ q_2 ≥ … ≥ 0` of an operator `Q` on `AB` (Eq. (1)):
the singular values of the coefficient matrix `M` (p. 2), in decreasing order and padded with
zeros. `opSchmidt Q 0` is `q_1`, `opSchmidt Q 1` is `q_2`. -/
noncomputable def opSchmidt {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    (Q : Matrix (a × b) (a × b) ℂ) : ℕ → ℝ :=
  singVals (realign Q)

/-- The Schmidt coefficients `ψ_1 ≥ ψ_2 ≥ … ≥ 0` of a vector `ψ` of `AB`
(`ψ = ∑_j ψ_j |j⟩|j⟩`): the singular values of its coefficient matrix `ψ_{(x,y)}`, decreasing,
padded with zeros. -/
noncomputable def schmidt {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) : ℕ → ℝ :=
  singVals (Matrix.of fun x y => ψ (x, y))

/-- The projector `|ψ⟩⟨ψ|` of a vector. -/
def proj {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- A unit vector: `∑ |ψ_i|² = 1`. -/
def IsUnitVec {n : Type*} [Fintype n] (ψ : n → ℂ) : Prop :=
  ∑ i, Complex.normSq (ψ i) = 1

/-! ### Norms, distances and spectra -/

/-- The operator norm `‖M‖ = max_{‖ψ‖=1} ‖M|ψ⟩‖` (p. 2): the norm of `M` as a continuous linear
map of the Euclidean space `ℂ^n`. -/
noncomputable def opNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n) M‖

/-- The trace norm `tr|X| = ∑ √(eigenvalues of X† X)`. -/
noncomputable def traceNorm {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- The trace distance `D(ρ, σ) = tr|ρ − σ|/2` (p. 4). -/
noncomputable def traceDist {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2

/-- The `L1` distance `D(r, s) = ∑_y |r(y) − s(y)|/2` of two functions on a finite set (p. 4). -/
noncomputable def l1Dist {Y : Type*} [Fintype Y] (r s : Y → ℝ) : ℝ :=
  (∑ y, |r y - s y|) / 2

/-- The support (range) of an operator, as a subspace of `ℂ^n`. -/
def support {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Submodule ℂ (n → ℂ) :=
  LinearMap.range (Matrix.mulVecLin ρ)

/-- The generalized (Moore–Penrose) inverse square root `ρ^{-1/2}` of a Hermitian operator: in an
eigenbasis, `λ ↦ λ^{-1/2}` on nonzero eigenvalues and `0 ↦ 0` (the inverse taken on the support).
Set to `0` for a non-Hermitian argument (never used). -/
noncomputable def pinvSqrt {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  if h : ρ.IsHermitian then
    (h.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((if h.eigenvalues i = 0 then 0
        else (Real.sqrt (h.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
      (star (h.eigenvectorUnitary : Matrix n n ℂ))
  else 0

/-- The largest eigenvalue `λ_1` of a Hermitian operator (`0` for a non-Hermitian argument or an
empty index type). -/
noncomputable def lamMax {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : ℝ :=
  if h : M.IsHermitian then ⨆ i, h.eigenvalues i else 0

/-- `λ_1(ρ^{-1} σ)` with `ρ^{-1}` the generalized inverse (Eqs. (84), (85)): computed as the largest
eigenvalue of the Hermitian operator `ρ^{-1/2} σ ρ^{-1/2}`, which has the same nonzero eigenvalues
as `ρ^{-1} σ = ρ^{-1/2} (ρ^{-1/2} σ)` (`XY` and `YX` have the same nonzero spectrum). -/
noncomputable def lamRel {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  lamMax (pinvSqrt ρ * σ * pinvSqrt ρ)

end HarrowNielsenRobust


