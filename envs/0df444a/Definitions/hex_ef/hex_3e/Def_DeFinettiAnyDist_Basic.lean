-- Prove2me | Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
-- name    : DeFinettiAnyDist_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:59.249463+00:00
-- url     : https://prove2.me/theorems/ef3edb96-37f1-5526-a399-e04bbaa7cebf
-- title:
--   States, sites, partial traces, permutation unitaries, $P^{(m)}_{\mathrm{sym}}$, $d_m$, entrywise integrals and Haar measures
-- statement:
--   Section 3 (pp. 10–11) of the paper fixes its notation.
--
--   * A finite-dimensional Hilbert space $\mathcal H$ has a fixed orthonormal basis $\{|a\rangle\}$; operators are matrices in that basis and $\mathcal H^{\otimes n}$ has basis $|x_1\cdots x_n\rangle$ (sites $1,\dots,n$).
--   * $\mathcal D(\mathcal H)$ is the set of positive semidefinite unit-trace operators (density matrices). Pure states are unit vectors $|v\rangle$, with $v=|v\rangle\langle v|$; $\tau=\mathbb 1/d$ is the maximally mixed state.
--   * $X^{\otimes k}$ and $|v\rangle^{\otimes k}$ are tensor powers; $\operatorname{Tr}_B$ is the partial trace of a bipartite operator.
--   * $\operatorname{Tr}_{n-k}$ traces out the **last** $n-k$ sites of an operator on $\mathcal H^{\otimes n}$, and $X\otimes Y$ places $X$ on the first $k$ and $Y$ on the last $n-k$ sites. On $(\mathcal H_a\otimes\mathcal H_b)^{\otimes m}$ the partial traces $\operatorname{Tr}_{b^m}$, $\operatorname{Tr}_{a^m}$ and the products $X_{a^m}\otimes Y_{b^m}$ regroup the sites as $a^{\otimes m}\otimes b^{\otimes m}$.
--   * $U^\pi$ permutes the tensor factors: $U^\pi|x_1\cdots x_n\rangle=|x_{\pi^{-1}(1)}\cdots x_{\pi^{-1}(n)}\rangle$. A state is permutation invariant if $U^\pi\rho\,U^{\pi\dagger}=\rho$ for all $\pi\in S_n$; $\operatorname{Sym}^n(\mathcal H)=\{|\psi\rangle:U^\pi|\psi\rangle=|\psi\rangle\ \forall\pi\}$ (19); $P^{(m)}_{\mathrm{sym}}=\frac1{m!}\sum_\pi U^\pi$ and $d_m=\binom{m+D-1}{D-1}$ (20).
--   * Operator-valued integrals $\int F\,d\mu$ are taken entrywise, and "integrable" means every entry is integrable.
--   * $dU$ is a normalized Haar measure on the unitary group $U(\mathcal H)$: a probability measure invariant under left multiplication by unitaries. $d\phi$ is the normalized unitarily invariant measure on pure states: a probability measure on vectors, concentrated on unit vectors, invariant under every unitary. Both exist and are unique.
--
--   **Formalization Note** $\mathcal H=\alpha\to\mathbb C$ for a finite type $\alpha$; $\mathcal H^{\otimes n}$ is indexed by `Fin n → α`. The site split is an explicit equivalence `(Fin n → α) ≃ (Fin k → α) × (Fin (n-k) → α)`. Matrices carry the entrywise Borel σ-algebra (one instance in this namespace), which induces the σ-algebras on density matrices and unitaries. Invariance is stated on measurable sets through preimages, so no pushforward of a non-measurable map occurs. $d_m$ is the closed form of (20) (valid for $D\ge1$).
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Section 3, pp. 10-11, Eqs. (17)-(21)

import Mathlib

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-!
# Systems, states, sites, partial traces, permutations, symmetric subspace, Haar predicates

Ye, Bergh, Datta, *Quantum de Finetti theorems for states and channels in any distance
measure*, arXiv:2609.40343v1, Section 3 (Mathematical preliminaries), pp. 10-11, Eqs. (17)-(21).

* A finite-dimensional Hilbert space `ℋ` is `α → ℂ` for a finite index type `α` (its fixed
  orthonormal basis `{|a⟩}`); operators are `Matrix α α ℂ`; `ℋ^{⊗n}` is indexed by sites
  `Fin n → α`, site `t` carrying the `t`-th tensor factor.
* `𝒟(ℋ)`: positive semidefinite matrices of unit trace (`IsState`, `State`).
* Pure states are unit vectors `v` (`IsUnitVec`), `|v⟩⟨v|` is `proj v`.
* `Tr_{n-k}` traces out the **last** `n - k` sites (`ptraceLast`); `X ⊗ Y` on the first `k` and
  the last `n - k` sites is `kronSites`.
* `U^π` permutes the tensor factors (`permMat`); `P^{(m)}_sym = (1/m!) Σ_π U^π` (`symProj`);
  `d_m = C(m + D - 1, D - 1)` (`symDim`).
* Operator-valued integrals are taken entrywise (`matInt`, `MatIntegrable`), which is the Bochner
  integral in any norm of the finite-dimensional matrix space.
* `dφ`, the normalized unitarily invariant measure on pure states, and `dU`, the normalized Haar
  measure on `U(ℋ)`, are characterized by invariance (`IsUniformPure`, `IsHaarUnitary`); both
  exist and are unique (compact group acting transitively).
-/

/-- Borel structure on complex matrices, entrywise (`Matrix m n ℂ` is `m → n → ℂ`). Every
measurable structure used below (density matrices, unitaries, channels) is induced from it. -/
noncomputable instance instMeasurableSpaceMatrix {m n : Type*} : MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `ρ ∈ 𝒟(ℋ)`: positive semidefinite with unit trace. -/
def IsState (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The type `𝒟(ℋ)` of density matrices (with the Borel structure of the matrix entries). -/
abbrev State (α : Type*) [Fintype α] := {ρ : Matrix α α ℂ // IsState ρ}

/-- A unit vector `|v⟩` (a pure state, `Σ_a |v_a|² = 1`). -/
def IsUnitVec (v : α → ℂ) : Prop :=
  ∑ a, ‖v a‖ ^ 2 = 1

/-- `|v⟩⟨v|`. -/
def proj (v : α → ℂ) : Matrix α α ℂ :=
  Matrix.vecMulVec v (star v)

/-- The maximally mixed state `τ = 𝟙/d`. -/
noncomputable def tau (α : Type*) [Fintype α] [DecidableEq α] : Matrix α α ℂ :=
  ((Fintype.card α : ℂ)⁻¹) • (1 : Matrix α α ℂ)

/-- `X^{⊗k}` on `ℋ^{⊗k}`: `(X^{⊗k})_{i,j} = Π_t X_{i_t, j_t}`. -/
def tpow (k : ℕ) (X : Matrix α α ℂ) : Matrix (Fin k → α) (Fin k → α) ℂ :=
  Matrix.of fun i j => ∏ t, X (i t) (j t)

/-- `|v⟩^{⊗k}`. -/
def vtpow (k : ℕ) (v : α → ℂ) : (Fin k → α) → ℂ :=
  fun i => ∏ t, v (i t)

/-- Partial trace over the second factor of `a × b`. -/
def ptraceR {a b : Type*} [Fintype b] (M : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  Matrix.of fun i j => ∑ x, M (i, x) (j, x)

/-- Partial trace over the first factor of `a × b`. -/
def ptraceL {a b : Type*} [Fintype a] (M : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  Matrix.of fun i j => ∑ x, M (x, i) (x, j)

/-- The sites of `ℋ^{⊗n}` split into the first `k` and the last `n - k` sites. -/
def siteSplit (α : Type*) (k n : ℕ) (hk : k ≤ n) :
    (Fin n → α) ≃ (Fin k → α) × (Fin (n - k) → α) :=
  ((finCongr (by omega : n = k + (n - k))).arrowCongr (Equiv.refl α)).trans
    (((finSumFinEquiv (m := k) (n := n - k)).symm.arrowCongr (Equiv.refl α)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _))

/-- `Tr_{n-k}`: trace out the last `n - k` sites of an operator on `ℋ^{⊗n}`. -/
def ptraceLast {k n : ℕ} (hk : k ≤ n) (M : Matrix (Fin n → α) (Fin n → α) ℂ) :
    Matrix (Fin k → α) (Fin k → α) ℂ :=
  ptraceR (Matrix.reindex (siteSplit α k n hk) (siteSplit α k n hk) M)

/-- `X ⊗ Y` with `X` on the first `k` sites and `Y` on the last `n - k` sites. -/
def kronSites {k n : ℕ} (hk : k ≤ n) (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (Y : Matrix (Fin (n - k) → α) (Fin (n - k) → α) ℂ) : Matrix (Fin n → α) (Fin n → α) ℂ :=
  Matrix.reindex (siteSplit α k n hk).symm (siteSplit α k n hk).symm (X ⊗ₖ Y)

/-- `|x⟩ ⊗ |y⟩` with `x` on the first `k` sites and `y` on the last `n - k` sites. -/
def vkronSites {k n : ℕ} (hk : k ≤ n) (x : (Fin k → α) → ℂ) (y : (Fin (n - k) → α) → ℂ) :
    (Fin n → α) → ℂ :=
  fun i => x (siteSplit α k n hk i).1 * y (siteSplit α k n hk i).2

/-- Sites of a composite system: `(a × b)^{⊗m}` regrouped as `a^{⊗m} ⊗ b^{⊗m}`. -/
def regroup (a b : Type*) (m : ℕ) : (Fin m → a × b) ≃ (Fin m → a) × (Fin m → b) :=
  Equiv.arrowProdEquivProdArrow _ _ _

/-- `Tr_{b^m}`: trace out the `b`-part of every site of an operator on `(a b)^{⊗m}`. -/
def ptraceSitesR {a b : Type*} [Fintype b] {m : ℕ} (M : Matrix (Fin m → a × b) (Fin m → a × b) ℂ) :
    Matrix (Fin m → a) (Fin m → a) ℂ :=
  ptraceR (Matrix.reindex (regroup a b m) (regroup a b m) M)

/-- `Tr_{a^m}`: trace out the `a`-part of every site of an operator on `(a b)^{⊗m}`. -/
def ptraceSitesL {a b : Type*} [Fintype a] {m : ℕ} (M : Matrix (Fin m → a × b) (Fin m → a × b) ℂ) :
    Matrix (Fin m → b) (Fin m → b) ℂ :=
  ptraceL (Matrix.reindex (regroup a b m) (regroup a b m) M)

/-- `X_{a^m} ⊗ Y_{b^m}` as an operator on `(a b)^{⊗m}` (site by site regrouping). -/
def kronSitesProd {a b : Type*} {m : ℕ} (X : Matrix (Fin m → a) (Fin m → a) ℂ)
    (Y : Matrix (Fin m → b) (Fin m → b) ℂ) : Matrix (Fin m → a × b) (Fin m → a × b) ℂ :=
  Matrix.reindex (regroup a b m).symm (regroup a b m).symm (X ⊗ₖ Y)

/-- The permutation unitary `U^π` on `ℋ^{⊗n}`: `U^π |x_1 ⋯ x_n⟩ = |x_{π⁻¹(1)} ⋯ x_{π⁻¹(n)}⟩`,
i.e. the factor at site `t` is moved to site `π t`. -/
def permMat {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Fin n → α) (Fin n → α) ℂ :=
  Matrix.of fun i j => if i = j ∘ π.symm then 1 else 0

/-- Permutation invariance: `U^π ρ (U^π)† = ρ` for all `π ∈ S_n`. -/
def IsPermInvariant {n : ℕ} (ρ : Matrix (Fin n → α) (Fin n → α) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin n), permMat π * ρ * (permMat π)ᴴ = ρ

/-- `|ψ⟩ ∈ Sym^n(ℋ)` (Eq. (19)): `U^π |ψ⟩ = |ψ⟩` for all `π ∈ S_n`. -/
def IsSymVec {n : ℕ} (ψ : (Fin n → α) → ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin n), permMat π *ᵥ ψ = ψ

/-- `P^{(m)}_sym = (1/m!) Σ_{π ∈ S_m} U^π` (Eq. (20)), on `ℋ^{⊗m}` with `ℋ = α → ℂ`. -/
noncomputable def symProj (α : Type*) [Fintype α] [DecidableEq α] (m : ℕ) :
    Matrix (Fin m → α) (Fin m → α) ℂ :=
  ((Nat.factorial m : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin m), permMat π

/-- `d_m = dim Sym^m(ℋ) = C(m + D - 1, D - 1)` for `dim ℋ = D ≥ 1` (Eq. (20)). -/
def symDim (D m : ℕ) : ℕ :=
  Nat.choose (m + D - 1) (D - 1)

/-- Entrywise integral of a matrix-valued function: `(∫ F dμ)_{ij} = ∫ F_{ij} dμ`. -/
noncomputable def matInt {Ω : Type*} [MeasurableSpace Ω] {m n : Type*} (μ : Measure Ω)
    (F : Ω → Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j => ∫ x, F x i j ∂μ

/-- Every entry of `F` is `μ`-integrable (so `matInt μ F` is the Bochner integral of `F`). -/
def MatIntegrable {Ω : Type*} [MeasurableSpace Ω] {m n : Type*} (μ : Measure Ω)
    (F : Ω → Matrix m n ℂ) : Prop :=
  ∀ i j, Integrable (fun x => F x i j) μ

/-- `dU`: a normalized Haar measure on `U(β)`: a probability measure invariant under left
multiplication by every unitary. (It exists and is unique.) -/
def IsHaarUnitary (μ : Measure (Matrix.unitaryGroup β ℂ)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (V : Matrix.unitaryGroup β ℂ) (s : Set (Matrix.unitaryGroup β ℂ)), MeasurableSet s →
      μ ((fun U => V * U) ⁻¹' s) = μ s

/-- `dφ`: the normalized unitarily invariant measure on pure states of `ℋ = α → ℂ`, as a
probability measure on `α → ℂ` concentrated on unit vectors and invariant under every unitary.
(It exists and is unique; every integrand used depends on `|φ⟩⟨φ|` only.) -/
def IsUniformPure (μ : Measure (α → ℂ)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ v ∂μ, IsUnitVec v) ∧
    ∀ (U : Matrix.unitaryGroup α ℂ) (s : Set (α → ℂ)), MeasurableSet s →
      μ ((fun v => (U : Matrix α α ℂ) *ᵥ v) ⁻¹' s) = μ s

/-- A probability measure on pure states of `ℋ` (concentrated on unit vectors). -/
def IsPureStateMeasure (μ : Measure (α → ℂ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ v ∂μ, IsUnitVec v

end DeFinettiAnyDist


