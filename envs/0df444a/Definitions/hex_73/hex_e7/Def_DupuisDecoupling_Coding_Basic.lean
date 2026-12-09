-- Prove2me | Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic
-- name    : DupuisDecoupling_Coding_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T12:51:32.002679+00:00
-- url     : https://prove2.me/theorems/73e70bcb-8aec-5891-987c-dc206732b9ff
-- title:
--   Pure states, $M\cdot N$, partial isometries, superoperators, Stinespring dilations, purifications and $|\Phi\rangle$
-- statement:
--   Systems are finite-dimensional complex Hilbert spaces (p. 6), indexed by finite types; $A\otimes B$ is indexed by $a\times b$.
--
--   - $|\psi\rangle\langle\psi|$ (`ketbra`), unit vectors $\langle\psi|\psi\rangle=1$ (`IsUnitVec`); a pure state is $|\psi\rangle\langle\psi|$ for a unit vector.
--   - $M\cdot N=MNM^\dagger$ (p. 7, `conjBy`).
--   - A **partial isometry** $V^{A\to B}$: $V^\dagger V$ and $VV^\dagger$ are projectors (p. 7); an **isometry**: $V^\dagger V=\mathbb I$.
--   - A **superoperator** is a completely positive linear map $L(A)\to L(B)$, not necessarily trace preserving (p. 7); in Kraus form $\Phi(X)=\sum_{i<k}K_iXK_i^\dagger$ (`IsCP`). A **channel** is in addition trace preserving (`IsChannel`).
--   - $(\Phi\otimes\mathbb I^R)(X)$ and $(\mathbb I^R\otimes\Phi)(X)$: $\Phi$ applied to every block (`onFirst`, `onSecond`).
--   - $\mathrm{Tr}_B$ of an operator on $A\otimes B\otimes R$ (`trMiddle`); an operator on $A$ as an operator on $A\otimes T$, $T$ trivial (`toUnit`), for unconditional entropies.
--   - For a Stinespring dilation $U^{A'\to CE}$ (p. 10): $\mathcal N(X)=\mathrm{Tr}_E[U\cdot X]$ (`stineOut`) and the complementary channel $\bar{\mathcal N}(X)=\mathrm{Tr}_C[U\cdot X]$ (`stineEnv`).
--   - **Purification** (Definition 3.1, p. 33): a normalized $|\psi\rangle\in A\otimes B$ with $\mathrm{Tr}_B|\psi\rangle\langle\psi|=\rho^A$.
--   - $|\Phi\rangle^{AA'}=|A|^{-1/2}\sum_i|a_i\rangle|a'_i\rangle$ in canonical bases matched by a bijection $A\cong A'$ (`maxEntVec`).
--
--   **Formalization Note** CP maps are written in Kraus form (Choi–Kraus theorem: a linear map on finite-dimensional matrix algebras is completely positive iff it has finitely many Kraus operators), so `IsCP` adds no condition. `onFirst Φ` equals $\Phi\otimes\mathbb I$ for linear $\Phi$; it is only applied to CP maps. No junk values.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Notation and §§2.1-2.2, pp. 6-10, and Definition 3.1, p. 33

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_6a.hex_e7.Def_DupuisDecoupling_Decoupling_Basic

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
Notation and §2.1-2.2, pp. 6-10 (PDF 18-22); Definition 3.1, p. 33 (PDF 45).

* All Hilbert spaces are complex and finite-dimensional (p. 6); a system `A` is a finite index
  type `a`, vectors are functions `a → ℂ`, operators are matrices. `A ⊗ B` is indexed by `a × b`
  (Mathlib's Kronecker convention `⊗ₖ`).
* `M · N = M N M†` (p. 7): `conjBy M N`. For a ket `|ψ⟩`, `ψ` is its density operator `|ψ⟩⟨ψ|`
  (`ketbra ψ`).
* A *superoperator* is a completely positive linear map `L(A) → L(B)`, not necessarily trace
  preserving (p. 7). By the Choi-Kraus theorem these are exactly the maps
  `X ↦ Σ_i K_i X K_i†` with finitely many `K_i : A → B` (`IsCP`). A *channel* (CPTP map) is in
  addition trace preserving (`IsChannel`).
* A *partial isometry* `V^{A→B}` is an operator such that `V†V` and `VV†` are projectors
  (p. 7); an isometry satisfies `V†V = 1`.
* Applying a map on one factor with the identity on the other (`N ⊗ 𝕀`, p. 7): `onFirst`,
  `onSecond`; `onFirst Φ X` has the blocks `Φ(X_{st})`, which is `(Φ ⊗ 𝕀)(X)` for linear `Φ`.
* A Stinespring dilation of `N^{A′→C}` is a partial isometry `U_N^{A′→CE}` with
  `N(X) = Tr_E[U_N · X]` (p. 10); the complementary channel is `N̄(X) = Tr_C[U_N · X]`.
* Purification (Definition 3.1, p. 33): a normalized vector `|ψ⟩ ∈ A ⊗ B` with
  `Tr_B |ψ⟩⟨ψ| = ρ^A`.
* `|Φ⟩^{AA′} = |A|^{-1/2} Σ_i |a_i⟩|a′_i⟩` in canonical bases (p. 28 and p. 51).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace DupuisDecoupling.Coding

/-- The density operator `|ψ⟩⟨ψ|` of a ket `ψ` (Notation, p. 6: `ψ^A` for `|ψ⟩^A`). -/
def ketbra {n : Type} (ψ : n → ℂ) : Matrix n n ℂ :=
  vecMulVec ψ (star ψ)

/-- A normalized vector: `⟨ψ|ψ⟩ = 1`. A pure state is `ketbra ψ` for such a `ψ`. -/
def IsUnitVec {n : Type} [Fintype n] (ψ : n → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1

/-- `M · N = M N M†` (p. 7). -/
def conjBy {m n : Type} [Fintype n] (M : Matrix m n ℂ) (X : Matrix n n ℂ) : Matrix m m ℂ :=
  M * X * Mᴴ

/-- An isometry `V^{A→B}`: `V†V = 𝕀^A`. -/
def IsIsometry {m n : Type} [Fintype m] [DecidableEq n] (V : Matrix m n ℂ) : Prop :=
  Vᴴ * V = 1

/-- A superoperator (p. 7): a completely positive linear map, written in Kraus form
`Φ(X) = Σ_{i < k} K_i X K_i†` (Choi-Kraus); not necessarily trace preserving. -/
def IsCP {m n : Type} [Fintype n] (Φ : Matrix n n ℂ → Matrix m m ℂ) : Prop :=
  ∃ (k : ℕ) (K : Fin k → Matrix m n ℂ), ∀ X, Φ X = ∑ i, K i * X * (K i)ᴴ

/-- A channel: a completely positive trace-preserving superoperator. -/
def IsChannel {m n : Type} [Fintype m] [Fintype n] (Φ : Matrix n n ℂ → Matrix m m ℂ) : Prop :=
  IsCP Φ ∧ ∀ X, (Φ X).trace = X.trace

/-- `(Φ ⊗ 𝕀^R)(X)` for `X` on `A ⊗ R`: the block `X_{st} = (𝕀 ⊗ ⟨s|) X (𝕀 ⊗ |t⟩)` is replaced
by `Φ(X_{st})`. -/
def onFirst {a b r : Type} (Φ : Matrix a a ℂ → Matrix b b ℂ) (X : Matrix (a × r) (a × r) ℂ) :
    Matrix (b × r) (b × r) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun x y => X (x, p.2) (y, q.2)) p.1 q.1

/-- `(𝕀^R ⊗ Φ)(X)` for `X` on `R ⊗ A`. -/
def onSecond {a b r : Type} (Φ : Matrix a a ℂ → Matrix b b ℂ) (X : Matrix (r × a) (r × a) ℂ) :
    Matrix (r × b) (r × b) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun x y => X (p.1, x) (q.1, y)) p.2 q.2

/-- The partial trace over the middle factor, `Tr_B` of an operator on `A ⊗ B ⊗ R`
(indexed by `a × (b × r)`), giving an operator on `A ⊗ R`. -/
def trMiddle {a b r : Type} [Fintype b] (X : Matrix (a × b × r) (a × b × r) ℂ) :
    Matrix (a × r) (a × r) ℂ :=
  Matrix.of fun p q => ∑ k, X (p.1, k, p.2) (q.1, k, q.2)

/-- An operator on `A` viewed as an operator on `A ⊗ T` with `T` a trivial (one-dimensional)
system: unconditional entropies are conditional entropies given a trivial system (p. 19). -/
def toUnit {a : Type} (ρ : Matrix a a ℂ) : Matrix (a × Unit) (a × Unit) ℂ :=
  ρ.submatrix Prod.fst Prod.fst

/-- The channel `N(X) = Tr_E[U · X]` of a Stinespring dilation `U^{A′→CE}` (p. 10). -/
def stineOut {a' c e : Type} [Fintype a'] [Fintype e] (U : Matrix (c × e) a' ℂ)
    (X : Matrix a' a' ℂ) : Matrix c c ℂ :=
  WildeQIT.partialTraceRight (conjBy U X)

/-- The complementary channel `N̄(X) = Tr_C[U · X]` of the Stinespring dilation `U^{A′→CE}`
(p. 10, p. 48). -/
def stineEnv {a' c e : Type} [Fintype a'] [Fintype c] (U : Matrix (c × e) a' ℂ)
    (X : Matrix a' a' ℂ) : Matrix e e ℂ :=
  WildeQIT.partialTraceLeft (conjBy U X)

/-- Definition 3.1 (Purification, p. 33): `ψ` is a normalized vector in `A ⊗ B` with
`Tr_B |ψ⟩⟨ψ| = ρ^A`. -/
def IsPurification {a b : Type} [Fintype a] [Fintype b] (ρ : Matrix a a ℂ) (ψ : a × b → ℂ) :
    Prop :=
  IsUnitVec ψ ∧ WildeQIT.partialTraceRight (ketbra ψ) = ρ

/-- The maximally entangled vector `|Φ⟩^{AA′} = |A|^{-1/2} Σ_i |a_i⟩|a′_i⟩` in canonical bases,
where `A′ ≅ A` via the bijection `e` of canonical bases (p. 28, p. 51). -/
noncomputable def maxEntVec {a a' : Type} [Fintype a] [DecidableEq a'] (e : a ≃ a') :
    a × a' → ℂ :=
  fun p => if e p.1 = p.2 then ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ else 0

end DupuisDecoupling.Coding


