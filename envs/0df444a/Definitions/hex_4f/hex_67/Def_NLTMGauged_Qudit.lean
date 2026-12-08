-- Prove2me | Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit
-- name    : NLTMGauged_Qudit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:20.07773+00:00
-- url     : https://prove2.me/theorems/4f678524-35a6-5338-8244-36631a2c8544
-- title:
--   Qudit systems, cyclic Weyl Paulis, supports, qudit stabilizer states, projectors and norms (§2.1)
-- statement:
--   A finite qudit system has a finite site set $V$ and local dimensions $d:V\to\mathbb N$ (unequal and composite dimensions allowed); its Hilbert space is $\bigotimes_v\mathbb C^{d_v}$ with computational basis the configurations $x=(x_v)_v$, $x_v\in\{0,\dots,d_v-1\}$. Operators are complex matrices indexed by configurations; vectors are complex functions of configurations with the standard inner product.
--
--   1. $X_v|a\rangle=|a+1\bmod d_v\rangle$, $Z_v|a\rangle=e^{2\pi i a/d_v}|a\rangle$; `weyl d a b` $=\bigotimes_v X_v^{a_v}Z_v^{b_v}$ for integer exponents (read mod $d_v$), the cyclic Weyl convention of footnote 1. A **generalized Pauli operator** is a unit-modulus scalar times such a product.
--   2. `embedOp R A` $=A\otimes I_{R^c}$; $O$ is **supported within** $R$ if $O=O_R\otimes I_{R^c}$; `opSupport O` is the set of sites $v$ for which $O$ is not of the form $O'\otimes I_v$ (the least support; $|\mathrm{supp}\,O|$ is its cardinality).
--   3. A **qudit stabilizer group** is a finite set of generalized Paulis containing $I$, closed under products, pairwise commuting and containing no nonidentity scalar. A **pure qudit stabilizer state** is a unit vector spanning the common $+1$ eigenspace (`commonFix`) of such a group.
--   4. Density matrices (positive semidefinite, trace one); orthogonal projectors (Hermitian idempotents); `projOnto W` the orthogonal projector onto a subspace $W$; `opNorm` the operator norm $\|\cdot\|_\infty$; `specProj H S` $=1_S(H)$, the projector onto the span of eigenvectors of $H$ with eigenvalue in $S\subseteq\mathbb R$; kernels and ranges of matrices; `expect H ψ` $=\mathrm{Re}\langle\psi|H|\psi\rangle$.
--   5. Qubit Pauli strings $\sigma_{p_1}\otimes\cdots\otimes\sigma_{p_M}$ ($\sigma_0=I,\sigma_1=X,\sigma_2=Y,\sigma_3=Z$), signed strings $\pm\sigma_p$, and independence of signed strings (no product of a nonempty subfamily equals $\pm I$), used in Corollary 21.
--
--   **Formalization Note** A stabilizer state is unique up to phase, which is why it is stated as spanning the one-dimensional common eigenspace. Generalized Paulis on unequal or composite dimensions use the cyclic convention, not the finite-field trace convention.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Section 2.1, Eqs. (1)-(2) and footnote 1, pp. 3-4

import Mathlib

/-!
# Qudit systems, generalized Pauli operators and qudit stabilizer states

Wei, Han, Li, Liu, *NLTM Hamiltonians from gauged sheaf quantum locally testable codes*,
arXiv:2609.40220v1, Section 2.1, Eqs. (1)-(2) and footnote 1, pp. 3-4.

A finite qudit system is a finite site type `V` with local dimensions `d : V → ℕ` (unequal and
composite dimensions allowed). A computational basis state is a configuration
`x : ∀ v, Fin (d v)`; operators are complex matrices indexed by configurations, vectors are
functions on configurations (inner product `star x ⬝ᵥ y`).

**Formalization Note.**
* `weyl d a b = ⊗_v X_v^{a_v} Z_v^{b_v}` with `X_v|a⟩ = |a+1 mod d_v⟩`, `Z_v|a⟩ = e^{2πia/d_v}|a⟩`
  (cyclic Weyl convention of footnote 1, not the finite-field one); exponents are integers, read
  modulo `d_v`. A generalized Pauli operator is a unit scalar times such a product.
* `SupportedOn O R`: `O = O_R ⊗ I_{R^c}`. `opSupport O` is the set of sites on which `O` acts
  nontrivially (`v ∈ opSupport O` iff `O` is not of the form `O' ⊗ I_v`); it is the least `R`
  with `SupportedOn O R`, and `|supp O| = (opSupport O).card`.
* A *stabilizer group* is a finite set of generalized Paulis closed under products, containing
  `1`, pairwise commuting and containing no nonidentity scalar. A pure qudit stabilizer state is a
  unit vector spanning the common `+1` eigenspace of such a group (unique up to phase).
* `projOnto W` is the orthogonal projector (as a matrix) onto a subspace `W` of `ι → ℂ`,
  for the standard inner product; `opNorm` is the operator (spectral) norm; `specProj H S` is the
  orthogonal projector onto the span of the eigenvectors of `H` with eigenvalue in `S`, i.e. the
  spectral projector `1_S(H)` of a Hermitian `H`.
-/

open Matrix
open scoped ComplexOrder

namespace NLTMGauged

/-- Configurations (computational basis labels) of a qudit system with local dimensions `d`. -/
abbrev Config {V : Type} (d : V → ℕ) := ∀ v, Fin (d v)

/-- Operators on the qudit system `⊗_v ℂ^{d v}`. -/
abbrev Op {V : Type} (d : V → ℕ) := Matrix (Config d) (Config d) ℂ

/-- Operators on the qubit system with site set `V` (`d v = 2` for every `v`). -/
abbrev QOp (V : Type) := Matrix (V → Fin 2) (V → Fin 2) ℂ

/-- `weyl d a b = ⊗_v X_v^{a_v} Z_v^{b_v}`:
`⟨x| X^a Z^b |y⟩ = e^{2πi Σ_v b_v y_v / d_v}` if `x_v ≡ y_v + a_v (mod d_v)` for all `v`, else `0`. -/
noncomputable def weyl {V : Type} [Fintype V] (d : V → ℕ) (a b : V → ℤ) : Op d :=
  Matrix.of fun x y =>
    if ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a v [ZMOD (d v : ℤ)] then
      ∏ v, Complex.exp (2 * Real.pi * Complex.I * ((b v : ℂ) * ((y v : ℕ) : ℂ)) / (d v : ℂ))
    else 0

/-- A generalized Pauli operator: a scalar phase times `⊗_v X_v^{a_v} Z_v^{b_v}`. -/
def IsGenPauli {V : Type} [Fintype V] {d : V → ℕ} (O : Op d) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ a b : V → ℤ, O = c • weyl d a b

/-- The operator `A ⊗ I_{R^c}` for `A` an operator on the sites of `R`. -/
def embedOp {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (R : Finset V)
    (A : Matrix (∀ v : R, Fin (d v)) (∀ v : R, Fin (d v)) ℂ) : Op d :=
  Matrix.of fun x y =>
    if ∀ v, v ∉ R → x v = y v then A (fun v => x v) (fun v => y v) else 0

/-- `O` is supported within `R`: `O = O_R ⊗ I_{R^c}`. -/
def SupportedOn {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (O : Op d) (R : Finset V) : Prop :=
  ∃ A, O = embedOp R A

open scoped Classical in
/-- The support of `O`: the sites `v` such that `O` is not of the form `O' ⊗ I_v`. -/
noncomputable def opSupport {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (O : Op d) :
    Finset V :=
  Finset.univ.filter fun v => ¬ SupportedOn O (Finset.univ.erase v)

/-- The common `+1` eigenspace `{φ | g φ = φ for all g ∈ G}` of a set of operators. -/
def commonFix {ι : Type} [Fintype ι] [DecidableEq ι] (G : Set (Matrix ι ι ℂ)) :
    Submodule ℂ (ι → ℂ) :=
  ⨅ g ∈ G, LinearMap.ker (Matrix.toLin' (g - 1))

/-- A qudit stabilizer group: a finite set of generalized Pauli operators, containing `1`,
closed under products, pairwise commuting, and containing no nonidentity scalar. -/
def IsPauliStabGroup {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (G : Set (Op d)) :
    Prop :=
  G.Finite ∧ (1 : Op d) ∈ G ∧ (∀ g ∈ G, ∀ h ∈ G, g * h ∈ G) ∧ (∀ g ∈ G, IsGenPauli g) ∧
    (∀ g ∈ G, ∀ h ∈ G, g * h = h * g) ∧ (∀ c : ℂ, c • (1 : Op d) ∈ G → c = 1)

/-- A pure qudit stabilizer state: a unit vector spanning the common `+1` eigenspace of a
qudit stabilizer group (the unique common `+1` eigenstate up to phase). -/
def IsStabilizerState {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (ψ : Config d → ℂ) :
    Prop :=
  star ψ ⬝ᵥ ψ = 1 ∧
    ∃ G : Set (Op d), IsPauliStabGroup G ∧ commonFix G = Submodule.span ℂ {ψ}

/-- Density matrices: positive semidefinite of trace one. -/
def IsDensity {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Orthogonal projectors: Hermitian idempotents. -/
def IsOrthProj {ι : Type} [Fintype ι] (P : Matrix ι ι ℂ) : Prop :=
  P * P = P ∧ P.IsHermitian

/-- The orthogonal projector onto a subspace `W` of `ι → ℂ` (standard inner product). -/
noncomputable def projOnto {ι : Type} [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → ℂ)) :
    Matrix ι ι ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm
    ((W.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap).starProjection)

/-- The operator norm `‖M‖_∞` (largest singular value). -/
noncomputable def opNorm {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖

/-- Kernel of a matrix, as a subspace. -/
def matKer {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  LinearMap.ker (Matrix.toLin' H)

/-- Range (image) of a matrix, as a subspace. -/
def matRange {ι κ : Type} [Fintype κ] [DecidableEq κ] (W : Matrix ι κ ℂ) :
    Submodule ℂ (ι → ℂ) :=
  LinearMap.range (Matrix.toLin' W)

/-- The spectral projector `1_S(H)`: the orthogonal projector onto the span of the eigenvectors
of `H` whose eigenvalue lies in `S ⊆ ℝ`. -/
noncomputable def specProj {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (S : Set ℝ) : Matrix ι ι ℂ :=
  projOnto (⨆ μ ∈ S, Module.End.eigenspace (Matrix.toLin' H) (μ : ℂ))

/-- Two subspaces are orthogonal for the standard inner product. -/
def SubOrth {ι : Type} [Fintype ι] (W W' : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W', star x ⬝ᵥ y = 0

/-- The real expectation value `Re ⟨ψ|H|ψ⟩`. -/
noncomputable def expect {ι : Type} [Fintype ι] (H : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (H *ᵥ ψ)).re

/-- The single-qubit Pauli matrices `σ_0 = I, σ_1 = X, σ_2 = Y, σ_3 = Z`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- The Pauli string `σ_{p_1} ⊗ ⋯ ⊗ σ_{p_M}` on the qubits `V`. -/
def pauliString {V : Type} [Fintype V] (p : V → Fin 4) : QOp V :=
  Matrix.of fun x y => ∏ v, pauliMat (p v) (x v) (y v)

/-- A signed (Hermitian) Pauli string `±σ_{p_1} ⊗ ⋯ ⊗ σ_{p_M}`. -/
def IsSignedPauliString {V : Type} [Fintype V] (κ : QOp V) : Prop :=
  ∃ sgn : ℂ, (sgn = 1 ∨ sgn = -1) ∧ ∃ p : V → Fin 4, κ = sgn • pauliString p

/-- Signed Pauli strings `κ_1, …, κ_s` are independent: no product of a nonempty subfamily is
`±I`. -/
def PauliIndependent {V : Type} [Fintype V] [DecidableEq V] {s : ℕ} (κ : Fin s → QOp V) : Prop :=
  ∀ T : Finset (Fin s), T.Nonempty →
    (List.ofFn fun j => if j ∈ T then κ j else 1).prod ≠ 1 ∧
    (List.ofFn fun j => if j ∈ T then κ j else 1).prod ≠ -1

end NLTMGauged


