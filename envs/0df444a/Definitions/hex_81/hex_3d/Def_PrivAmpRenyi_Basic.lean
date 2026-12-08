-- Prove2me | Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic
-- name    : PrivAmpRenyi_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:04.900483+00:00
-- url     : https://prove2.me/theorems/813df498-eabf-5407-a632-2f1dc15d6714
-- title:
--   Density operators, normal and CQ operators, support inclusion, powers on the support, partial trace
-- statement:
--   All Hilbert spaces are finite-dimensional with a fixed computational basis $\{|a\rangle\}$; a system $A$ is a finite index set and $A\otimes E$ is indexed by $A\times E$.
--
--   * $\mathrm D(A)$: positive semidefinite operators of unit trace (**density operators**).
--   * $\mathrm N(A)$: **normal** operators, $XX^\dagger=X^\dagger X$.
--   * A **CQ operator** on $A\otimes B$ is $X_{AB}=\sum_a|a\rangle\langle a|\otimes X_B(a)$ with $X_B(a)\in\mathrm L(B)$ arbitrary (not necessarily positive): every matrix entry between different classical values $a\neq a'$ vanishes.
--   * $\rho$ is **supported on the support of $\tau$** if the range of $\rho$ is contained in the range of $\tau$; with $\tau=\mathbb 1_A\otimes\sigma_E$ this is "$\rho_{AE}$ is supported on $A\otimes\operatorname{supp}(\sigma_E)$".
--   * For a positive semidefinite $\sigma$ and real $s$, $\sigma^s$ is taken **on the support** of $\sigma$: each nonzero eigenvalue $x$ becomes $x^s$ and the eigenvalue $0$ stays $0$ (for $s<0$ this is the generalized inverse power).
--   * $\operatorname{Tr}_A X_{AB}$ is the **partial trace** over $A$, with entries $\sum_a X_{(a,b),(a,b')}$.
--
--   **Formalization Note** Operators are complex matrices indexed by finite types. The power on the support is the continuous functional calculus of $x\mapsto x^s$ ($x\neq0$), $0\mapsto0$. Support inclusion is the inclusion of column spaces (ranges of the linear maps $v\mapsto\rho v$).
-- source:
--   Dupuis, Privacy amplification and decoupling without smoothing, arXiv:2105.05342v2, Section 2.1 (notation table and CQ operators), p. 4; support convention of Definition 1, p. 4

import Mathlib

open Matrix
open scoped Kronecker ComplexOrder

namespace PrivAmpRenyi

/-!
# Systems, states, normal and CQ operators, supports, generalized powers, partial trace

Dupuis, *Privacy amplification and decoupling without smoothing*, arXiv:2105.05342v2,
Section 2.1, p. 4 (notation table and the definition of CQ operators).

* A quantum system is a finite index type `A`; operators on `A` are `Matrix A A ℂ` (the standard
  computational basis `{|a⟩}` of the paper), and the system `A ⊗ E` is `A × E`.
* `D(A)`: positive semidefinite matrices of trace one (`IsDensity`).
* `N(A)`: normal operators, `X X† = X† X` (`IsNormal`).
* A **CQ operator** on `A ⊗ B` is `X_AB = Σ_a |a⟩⟨a| ⊗ X_B(a)` with arbitrary `X_B(a) ∈ L(B)`,
  i.e. block diagonal in the classical register `A` (`IsCQ`).
* "`ρ` is supported on `A ⊗ supp(σ)`" is the range inclusion `range ρ ⊆ range (𝟙_A ⊗ σ)`
  (`SupportedOn ρ (1 ⊗ₖ σ)`).
* `σ^s` for a positive semidefinite `σ` is the power taken on the support of `σ` (the generalized
  inverse for `s < 0`): eigenvalue `x ↦ x^s` for `x ≠ 0` and `0 ↦ 0` (`genPow`).
* `Tr_A`: the partial trace over the first factor (`partialTraceA`).
-/

/-- `D(A)`: a density operator, positive semidefinite with unit trace (p. 4). -/
def IsDensity {A : Type*} [Fintype A] (ρ : Matrix A A ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- `N(A)`: a normal operator, `X X† = X† X` (p. 4). -/
def IsNormal {A : Type*} [Fintype A] (X : Matrix A A ℂ) : Prop :=
  X * Xᴴ = Xᴴ * X

/-- A CQ operator on `A ⊗ B` (p. 4): `X_AB = Σ_a |a⟩⟨a| ⊗ X_B(a)` with `X_B(a) ∈ L(B)` arbitrary,
i.e. every entry between different classical values `a ≠ a'` vanishes. -/
def IsCQ {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∀ (a a' : A) (b b' : B), a ≠ a' → X (a, b) (a', b') = 0

/-- `ρ` is supported on the support of `τ`: the range (column space) of `ρ` is contained in the
range of `τ`. With `τ = 𝟙_A ⊗ σ_E` this is "`ρ_AE` is supported on `A ⊗ supp(σ_E)`". -/
def SupportedOn {n : Type*} [Fintype n] (ρ τ : Matrix n n ℂ) : Prop :=
  LinearMap.range ρ.mulVecLin ≤ LinearMap.range τ.mulVecLin

/-- The power `σ^s` of a positive semidefinite (Hermitian) matrix taken on its support: the
eigenvalues `x ≠ 0` go to `x ^ s`, the eigenvalue `0` goes to `0`. For `s < 0` this is the
generalized-inverse power used in the sandwiched Rényi entropy (`σ^{(1-α)/(2α)}`, p. 4). -/
noncomputable def genPow {n : Type*} [Fintype n] [DecidableEq n] (s : ℝ) (σ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else x ^ s) σ

/-- The partial trace over the first factor, `Tr_A X_AB`, with entries `Σ_a X_{(a,b),(a,b')}`. -/
def partialTraceA {A B : Type*} [Fintype A] (X : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ a, X (a, b) (a, b')

end PrivAmpRenyi


