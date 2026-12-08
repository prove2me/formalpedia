-- Prove2me | Definitions.hex_60.hex_f6.Def_DistMonogamy_Quantum
-- name    : DistMonogamy_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:49.017097+00:00
-- url     : https://prove2.me/theorems/60f670be-8504-5759-8ff3-d78cef6aed77
-- title:
--   Density matrices, channels, trace distance, the normalized Choi state, tensor products of maps and marginals on subsets of systems
-- statement:
--   Systems are finite-dimensional: a system with orthonormal basis indexed by a finite set $A$ is $\mathbb C^A$, and its operators are complex $A\times A$ matrices.
--
--   - A **state** (density matrix) $\rho$ on $A$ is positive semidefinite with $\operatorname{Tr}\rho=1$.
--   - A **channel** $\mathcal N:A\to B$ is a linear map from $A\times A$ to $B\times B$ matrices that is completely positive ($\mathcal N\otimes\mathrm{id}_{\mathbb C^n}$ is positive for every $n$) and trace preserving.
--   - The **trace norm** is $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}$ (the sum of the singular values of $X$), and the **trace distance** of $\rho,\sigma$ is $\tfrac12\|\rho-\sigma\|_1$.
--   - The **maximally entangled state** on $R\otimes A'$ with $R\cong A'$, $d=\dim R$, is $\phi_{RA'}=\frac1d\sum_{i,j=1}^d|ii\rangle\langle jj|$, and the (normalized) **Choi state** of a linear map $\mathcal N:A'\to B'$ is $J_{\mathcal N}=(\mathrm{id}_R\otimes\mathcal N)(\phi_{RA'})$ on $R\otimes B'$.
--   - For a finite family of linear maps $\mathcal N_i:A_i\to B_i$ the **tensor product** $\bigotimes_i\mathcal N_i$ acts on $\bigotimes_iA_i$ by $(\bigotimes_i\mathcal N_i)(X)_{y,y'}=\sum_{x,x'}X_{x,x'}\prod_i\mathcal N_i(|x_i\rangle\langle x'_i|)_{y_i,y'_i}$; the **tensor power** $\mathcal N^{\otimes n}:A^{\otimes n}\to B^{\otimes n}$ is the case $\mathcal N_i=\mathcal N$, $i=1,\dots,n$.
--   - For systems $B_i$, $i\in I$ finite, and $S\subseteq I$, $B_S:=\bigotimes_{i\in S}B_i$, and the **marginal** $\sigma_{AB_S}=\operatorname{Tr}_{B_{I\setminus S}}\sigma_{AB_I}$. For disjoint $S,T$, $\sigma_{AB_SB_T}$ is the marginal on $A$, $B_S$ and $B_T$, regarded on $A\otimes(B_S\otimes B_T)$.
--   - $\rho_A=\operatorname{Tr}_B\rho_{AB}$; for $\rho_{AB}$ and $\tau_{CD}$, $\rho_{AB}\otimes\tau_{CD}$ is regarded on $(A\otimes C)\otimes(B\otimes D)$, and $\rho_{AB}^{\otimes n}$ on $A^{\otimes n}\otimes B^{\otimes n}$ (canonical reorderings).
--
--   **Formalization Note** Linear maps, complete positivity, trace preservation and the Kronecker product of maps are the published `MatrixMap`, `MatrixMap.IsCompletelyPositive`, `MatrixMap.IsTracePreserving` and `⊗ₖₘ`. A composite system is the product index type; $A^{\otimes n}$ is `Fin n → A`; a family $B_i$ is the pi type `(i : ι) → b i`, and $B_S$ the pi type over the subtype `{i // i ∈ S}`, so no ordering of $S$ is needed. The trace norm is $\sum_i\sqrt{\lambda_i(X^\dagger X)}$ via Mathlib's Hermitian eigenvalues. `maxEnt` uses $1/|A|$, so `choiState` is the normalized Choi state of the paper (trace one for a channel).
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Preliminaries, p. 2 (channels, Choi state J_N, maximally entangled state ϕ, trace distance); Main Results, p. 2 (B_S)

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap

/-!
Finite-dimensional quantum states and channels (Ahmed–Smith, *Distributed Monogamy of
Entanglement limits Quantum Channel Simulation*, arXiv:2607.08591v2, Preliminaries, p. 2).

A system is a finite index type `A` (the Hilbert space `ℂ^A`); operators are complex matrices
`Matrix A A ℂ`. Linear maps between matrix spaces are the published `MatrixMap A B ℂ`
(`Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ`) with the published predicates
`MatrixMap.IsCompletelyPositive` (`M ⊗ id_{ℂ^n}` is positive for every `n`) and
`MatrixMap.IsTracePreserving`; `⊗ₖₘ` is the Kronecker (tensor) product of matrix maps.
A composite system `A ⊗ B` is the index type `A × B`; a family of systems `B_i` is the
pi type `(i : ι) → b i`, and the subsystem `B_S = ⊗_{i ∈ S} B_i` of a finset `S` is the pi type
over the subtype `{i // i ∈ S}` (no ordering of `S` is involved).
-/

namespace DistMonogamy

/-- A density matrix (quantum state) on the system `A`: positive semidefinite with trace one. -/
def IsState {A : Type*} [Fintype A] (ρ : Matrix A A ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A quantum channel: a completely positive trace-preserving linear map. -/
def IsChannel {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] (N : MatrixMap A B ℂ) :
    Prop :=
  N.IsCompletelyPositive ∧ N.IsTracePreserving

/-- The trace norm `‖X‖₁ = Tr √(X† X)`: the sum of the singular values of `X`. -/
noncomputable def traceNorm {A : Type*} [Fintype A] [DecidableEq A] (X : Matrix A A ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- The trace distance `½ ‖ρ − σ‖₁`. -/
noncomputable def traceDist {A : Type*} [Fintype A] [DecidableEq A] (ρ σ : Matrix A A ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2

/-- The maximally entangled state `ϕ_{RA'} = (1/d) ∑_{i,j} |ii⟩⟨jj|` on `R ⊗ A'` with
`R ≅ A' = ℂ^A` and `d = |A|` (the first factor is the reference `R`). -/
noncomputable def maxEnt (A : Type*) [Fintype A] [DecidableEq A] : Matrix (A × A) (A × A) ℂ :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then (1 / (Fintype.card A : ℂ)) else 0

/-- The (normalized) Choi state `J_N = (id_R ⊗ N)(ϕ_{RA'})` of a linear map `N : A' → B'`,
on `R ⊗ B'` with `R ≅ A'`. -/
noncomputable def choiState {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (N : MatrixMap A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  (MatrixMap.id A ℂ ⊗ₖₘ N) (maxEnt A)

/-- The tensor product `⊗_{i ∈ ι} N_i` of a finite family of linear maps
`N_i : Matrix (a i) → Matrix (b i)`, acting on `⊗_i ℂ^{a i}` (the pi index type):
`(⊗_i N_i)(X)_{y y'} = ∑_{x,x'} X_{x x'} ∏_i N_i(|x_i⟩⟨x'_i|)_{y_i y'_i}`. -/
noncomputable def piKron {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι → Type*}
    [∀ i, Fintype (a i)] [∀ i, DecidableEq (a i)] (N : ∀ i, MatrixMap (a i) (b i) ℂ) :
    MatrixMap ((i : ι) → a i) ((i : ι) → b i) ℂ where
  toFun X := Matrix.of fun y y' =>
    ∑ x, ∑ x', X x x' * ∏ i, N i (Matrix.single (x i) (x' i) 1) (y i) (y' i)
  map_add' X Y := by
    ext y y'
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext y y'
    simp [Finset.mul_sum, mul_assoc]

/-- The `n`-fold tensor power `N^{⊗n} : A^{⊗n} → B^{⊗n}` of a linear map (`A^{⊗n}` is the index
type `Fin n → A`). -/
noncomputable def tensorPow {A B : Type*} [Fintype A] [DecidableEq A] (N : MatrixMap A B ℂ)
    (n : ℕ) : MatrixMap (Fin n → A) (Fin n → B) ℂ :=
  piKron (fun _ : Fin n => N)

/-- Gluing a configuration `x` of the systems in `S` and `y` of the systems outside `S` into a
configuration of all systems. -/
def glue {ι : Type*} {b : ι → Type*} (S : Finset ι) [DecidablePred (· ∈ S)]
    (x : (i : {i // i ∈ S}) → b i) (y : (i : {i // i ∉ S}) → b i) : (i : ι) → b i :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩

/-- The marginal `σ_{A B_S} = Tr_{B_{S^c}} σ_{A B_1 … B_n}` of an operator on
`A ⊗ ⊗_{i ∈ ι} B_i` on `A` and the systems `B_i`, `i ∈ S`. -/
noncomputable def marginal {A ι : Type*} {b : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (b i)] (S : Finset ι) (σ : Matrix (A × ((i : ι) → b i)) (A × ((i : ι) → b i)) ℂ) :
    Matrix (A × ((i : {i // i ∈ S}) → b i)) (A × ((i : {i // i ∈ S}) → b i)) ℂ :=
  fun x x' => ∑ y : ((i : {i // i ∉ S}) → b i), σ (x.1, glue S x.2 y) (x'.1, glue S x'.2 y)

/-- Gluing configurations of the systems in `S`, in `T` and outside `S ∪ T` (used for disjoint
`S`, `T`; on `S ∩ T` the `S`-coordinate is taken). -/
def glue₂ {ι : Type*} {b : ι → Type*} (S T : Finset ι) [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ T)] (x : (i : {i // i ∈ S}) → b i) (y : (i : {i // i ∈ T}) → b i)
    (z : (i : {i // i ∉ S ∧ i ∉ T}) → b i) : (i : ι) → b i :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else if h' : i ∈ T then y ⟨i, h'⟩ else z ⟨i, h, h'⟩

/-- The marginal `σ_{A B_S B_T}` of an operator on `A ⊗ ⊗_i B_i` on `A`, `B_S` and `B_T`
(for disjoint `S`, `T`), as an operator on `A ⊗ (B_S ⊗ B_T)`. -/
noncomputable def marginal₂ {A ι : Type*} {b : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (b i)] (S T : Finset ι)
    (σ : Matrix (A × ((i : ι) → b i)) (A × ((i : ι) → b i)) ℂ) :
    Matrix (A × (((i : {i // i ∈ S}) → b i) × ((i : {i // i ∈ T}) → b i)))
      (A × (((i : {i // i ∈ S}) → b i) × ((i : {i // i ∈ T}) → b i))) ℂ :=
  fun x x' => ∑ z : ((i : {i // i ∉ S ∧ i ∉ T}) → b i),
    σ (x.1, glue₂ S T x.2.1 x.2.2 z) (x'.1, glue₂ S T x'.2.1 x'.2.2 z)

/-- The reduced operator `ρ_A = Tr_B ρ_{AB}`. -/
def traceOutRight {A B : Type*} [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a a' => ∑ b, ρ (a, b) (a', b)

/-- The tensor product `ρ_{AB} ⊗ τ_{CD}`, regarded as an operator on `(A ⊗ C) ⊗ (B ⊗ D)`
(the canonical reordering of `A ⊗ B ⊗ C ⊗ D`). -/
def tensorStates {A B C D : Type*} (ρ : Matrix (A × B) (A × B) ℂ)
    (τ : Matrix (C × D) (C × D) ℂ) : Matrix ((A × C) × (B × D)) ((A × C) × (B × D)) ℂ :=
  fun x y => ρ (x.1.1, x.2.1) (y.1.1, y.2.1) * τ (x.1.2, x.2.2) (y.1.2, y.2.2)

/-- The tensor power `ρ_{AB}^{⊗n}`, regarded as an operator on `A^{⊗n} ⊗ B^{⊗n}`
(the canonical reordering of `(A ⊗ B)^{⊗n}`). -/
def tensorPowState {A B : Type*} (ρ : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ :=
  fun x y => ∏ i, ρ (x.1 i, x.2 i) (y.1 i, y.2 i)

end DistMonogamy


