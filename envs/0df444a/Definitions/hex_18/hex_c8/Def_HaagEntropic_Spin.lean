-- Prove2me | Definitions.hex_18.hex_c8.Def_HaagEntropic_Spin
-- name    : HaagEntropic_Spin
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:29:53.911762+00:00
-- url     : https://prove2.me/theorems/18c8a325-8a54-54f7-82a6-aef8bb5df78d
-- title:
--   Quantum spin systems: quasi-local algebra, pure states, GNS, $M_X$, Haag duality, regional entropies, balls and shells
-- statement:
--   Sites form a set $\Xi$ (a subset $\Lambda\subset\mathbb R^k$, or $\mathbb Z$); the local algebra of a finite region $S$ is $A_S=\bigotimes_{x\in S}M_d(\mathbb C)$ (matrices indexed by configurations $S\to\{0,\dots,d-1\}$), with embeddings $X\mapsto X\otimes1$.
--
--   - A **state** on $A_\Xi=\bigotimes_\Xi M_d(\mathbb C)$ is a compatible family of positive normalized linear functionals on the $A_S$; it is **pure** if it is not a nontrivial convex combination of two states. A **representation** is a compatible family of unital $*$-representations; $(\mathcal H,\pi,\Omega)$ is a **GNS triple** of $\omega$ if $\omega=\langle\Omega,\pi(\cdot)\Omega\rangle$ and $\pi(A_{\mathrm{loc}})\Omega$ is dense.
--   - $M_X=\pi(A_X)''$ for any region $X$ (Eq. (7)); **Haag duality** for $X$: $M_X=M_{X^c}'$.
--   - $S(X)_\omega$ for finite $X$ is the von Neumann entropy (natural log) of the density matrix of $\omega|_{A_X}$.
--   - For $\Lambda\subset\mathbb R^k$ and $x_0\in\mathbb R^k$: $D_r=\{x\in\Lambda:|x-x_0|\le r\}$ (Eq. (8)), $X_{r,R}=\{x\in X:r<|x-x_0|\le R\}$ (Eq. (10)) and, for a region $A$ with complement $B$, $I(D_r:D_R^c\mid A_{r,R})_\omega=S(D_r\cup A_{r,R})+S(D_r\cup B_{r,R})-S(A_{r,R})-S(B_{r,R})$ (Eqs. (11), (4)).
--
--   **Formalization Note** Since $\pi|_{A_X}$ is faithful for finite $X$, the density-matrix entropy equals the paper's $S(M_X)_\Omega$. `regionEntropy` is applied only to finite regions (it is $0$ on infinite ones).
-- source:
--   Liu, van Luijk, arXiv:2609.13550v2, Section 2, Eqs. (6)-(11), p. 4

import Mathlib
import Definitions.hex_01.hex_57.Def_HollandsSanders_CFTBound_Entanglement
import Definitions.hex_a2.hex_ea.Def_HaagEntropic_Operators

/-!
Quantum spin systems (Liu and van Luijk, arXiv:2609.13550v2, Section 2, Eqs. (6)-(11), p. 4).

* Sites form a type `Ξ` (a lattice `Λ ⊂ ℝ^k`, or `ℤ` for chains); the site Hilbert space is `ℂ^d`.
  The local algebra of a finite region `S` is `A_S = ⊗_{x ∈ S} M_d(ℂ) = End(⊗_{x∈S} ℂ^d)`, realised
  as matrices indexed by configurations `S → Fin d`; `A_S ↪ A_T` (`S ⊆ T`) is `X ↦ X ⊗ 1_{T∖S}`.
* The quasi-local algebra `A_Ξ = ⊗_Ξ M_d(ℂ)` is the norm closure of `⋃_{S finite} A_S`; a state on
  it is the same as a compatible family of states on the local algebras (`QLState`), and a unital
  representation the same as a compatible family of unital `*`-representations (`QLRep`), by
  continuity.
* `(ℋ, π, Ω)` is a GNS triple of `ω` when `ω = ⟨Ω, π(·) Ω⟩` and `π(A_loc) Ω` is dense.
* `M_X = π(A_X)″` for any region `X ⊆ Ξ` is the bicommutant of `⋃_{S ⊆ X finite} π(A_S)`.
* `S(X)_ω` for a finite region is the von Neumann entropy (natural log) of the reduced state
  `ω|_{A_X}`, i.e. of its density matrix; it equals `S(M_X)_Ω` in any GNS representation, since
  `π` restricted to the simple algebra `A_X` is a faithful representation onto `M_X`.
-/

namespace HaagEntropic

open HollandsSanders.CFTBound
open scoped InnerProductSpace Matrix ComplexOrder

noncomputable section

attribute [local instance] Classical.propDecidable

variable {Ξ : Type*} (d : ℕ)

/-- The local algebra `A_S = ⊗_{x ∈ S} M_d(ℂ) ≅ End(⊗_{x ∈ S} ℂ^d)` of a finite region `S`. -/
abbrev LocalAlg (S : Finset Ξ) := Matrix (S → Fin d) (S → Fin d) ℂ

variable {d}

/-- The embedding `A_S ↪ A_T` (`S ⊆ T`), `X ↦ X ⊗ 1_{T ∖ S}`. -/
def embed {S T : Finset Ξ} (h : S ⊆ T) (X : LocalAlg d S) : LocalAlg d T :=
  fun σ τ => X (fun x => σ ⟨x.1, h x.2⟩) (fun x => τ ⟨x.1, h x.2⟩) *
    if ∀ y : T, y.1 ∉ S → σ y = τ y then 1 else 0

/-- `X ⊗ 1_{T ∖ S}` if `S ⊆ T`, and `0` otherwise (a total version of `embed`). -/
def ext (T : Finset Ξ) {S : Finset Ξ} (X : LocalAlg d S) : LocalAlg d T :=
  if h : S ⊆ T then embed h X else 0

variable (Ξ d)

/-- A state on the quasi-local algebra `A_Ξ = ⊗_Ξ M_d(ℂ)`, given by its (positive, normalised,
compatible) restrictions to the local algebras. -/
structure QLState where
  /-- the restriction of the state to `A_S` -/
  val : (S : Finset Ξ) → LocalAlg d S →ₗ[ℂ] ℂ
  pos : ∀ (S : Finset Ξ) (X : LocalAlg d S), 0 ≤ val S (Xᴴ * X)
  unital : ∀ S : Finset Ξ, val S 1 = 1
  compat : ∀ (S T : Finset Ξ) (h : S ⊆ T) (X : LocalAlg d S), val T (embed h X) = val S X

/-- A unital representation `π` of the quasi-local algebra `A_Ξ` on a Hilbert space `ℋ`, given by
its restrictions to the local algebras. -/
structure QLRep (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] where
  /-- the restriction of `π` to `A_S` -/
  rep : (S : Finset Ξ) → LocalAlg d S →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)
  /-- compatibility with the embeddings `A_S ↪ A_T` -/
  compat : ∀ (S T : Finset Ξ) (h : S ⊆ T) (X : LocalAlg d S), rep T (embed h X) = rep S X

variable {Ξ d}

/-- `ω` is pure: it is not a non-trivial convex combination of two states. -/
def QLState.IsPure (ω : QLState Ξ d) : Prop :=
  ∀ (ω₁ ω₂ : QLState Ξ d) (t : ℝ), 0 < t → t < 1 →
    (∀ S X, ω.val S X = (t : ℂ) * ω₁.val S X + ((1 - t : ℝ) : ℂ) * ω₂.val S X) →
      ∀ S X, ω₁.val S X = ω.val S X ∧ ω₂.val S X = ω.val S X

section Rep

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- `(ℋ, π, Ω)` is a GNS triple of `ω`: `ω(X) = ⟨Ω, π(X) Ω⟩` on every local algebra and
`π(A_loc) Ω` is dense in `ℋ`. -/
def IsGNS (ω : QLState Ξ d) (π : QLRep Ξ d ℋ) (Ω : ℋ) : Prop :=
  (∀ (S : Finset Ξ) (X : LocalAlg d S), ω.val S X = ⟪Ω, π.rep S X Ω⟫_ℂ) ∧
    Dense {v : ℋ | ∃ (S : Finset Ξ) (X : LocalAlg d S), v = π.rep S X Ω}

/-- `π(A_{X,loc})`: the images of the local algebras of the finite subsets of `X ⊆ Ξ`. -/
def localImage (π : QLRep Ξ d ℋ) (X : Set Ξ) : Set (ℋ →L[ℂ] ℋ) :=
  {T | ∃ (S : Finset Ξ) (_ : (S : Set Ξ) ⊆ X) (Y : LocalAlg d S), T = π.rep S Y}

/-- Eq. (7): the von Neumann algebra `M_X = π(A_X)″` of a region `X ⊆ Ξ`. -/
def regionVN (π : QLRep Ξ d ℋ) (X : Set Ξ) : Set (ℋ →L[ℂ] ℋ) :=
  (gen (localImage π X) : Set (ℋ →L[ℂ] ℋ))

/-- Haag duality for the region `X` in the representation `π`: `M_X = M_{Xᶜ}′`. -/
def HaagDualityRegion (π : QLRep Ξ d ℋ) (X : Set Ξ) : Prop :=
  regionVN π X = (commutantOf (regionVN π Xᶜ) : Set (ℋ →L[ℂ] ℋ))

end Rep

/-- The von Neumann entropy `Σ_i η(λ_i)` (`η(t) = −t log t`, natural log) of a Hermitian matrix with
eigenvalues `λ_i` (`0` for a non-Hermitian matrix, which never is a density matrix). -/
def matrixEntropy {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  if h : ρ.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0

/-- The density matrix `ρ_S` of the reduced state `ω|_{A_S}`: `ω(X) = Tr(ρ_S X)`, i.e.
`(ρ_S)_{στ} = ω(E_{τσ})`. -/
def densityMatrix (ω : QLState Ξ d) (S : Finset Ξ) : LocalAlg d S :=
  fun σ τ => ω.val S (Matrix.single τ σ 1)

/-- `S(S)_ω`: the von Neumann entropy of the reduced state of `ω` on the finite region `S`. -/
def localEntropy (ω : QLState Ξ d) (S : Finset Ξ) : ℝ := matrixEntropy (densityMatrix ω S)

/-- `S(X)_ω` for a region `X ⊆ Ξ`, meaningful (and used only) for finite `X`. -/
def regionEntropy (ω : QLState Ξ d) (X : Set Ξ) : ℝ :=
  if h : X.Finite then localEntropy ω h.toFinset else 0

/-! ## Balls and shells in `Λ ⊂ ℝ^k` (Eqs. (8), (10), (11)) -/

/-- The ball `D_r = {x ∈ Λ : |x − x₀| ≤ r}` (Eq. (8)). -/
def ballRegion {k : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin k))) (x₀ : EuclideanSpace ℝ (Fin k))
    (r : ℝ) : Set Λ :=
  {x | dist (x : EuclideanSpace ℝ (Fin k)) x₀ ≤ r}

/-- The shell `X_{r,R} = {x ∈ X : r < |x − x₀| ≤ R}` of a region `X ⊆ Λ` (Eq. (10)). -/
def shellRegion {k : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin k))} (X : Set Λ)
    (x₀ : EuclideanSpace ℝ (Fin k)) (r R : ℝ) : Set Λ :=
  {x | x ∈ X ∧ r < dist (x : EuclideanSpace ℝ (Fin k)) x₀ ∧
    dist (x : EuclideanSpace ℝ (Fin k)) x₀ ≤ R}

/-- Eq. (11) with Eq. (4): `I(D_r : D_Rᶜ | A_{r,R})_ω = S(D_r ∪ A_{r,R}) + S(D_r ∪ B_{r,R})
− S(A_{r,R}) − S(B_{r,R})`, `B = Aᶜ` (finite regions when the balls of `Λ` are finite). -/
def cmiBall {k : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin k))} (ω : QLState Λ d) (A : Set Λ)
    (x₀ : EuclideanSpace ℝ (Fin k)) (r R : ℝ) : ℝ :=
  regionEntropy ω (ballRegion Λ x₀ r ∪ shellRegion A x₀ r R)
    + regionEntropy ω (ballRegion Λ x₀ r ∪ shellRegion Aᶜ x₀ r R)
    - regionEntropy ω (shellRegion A x₀ r R) - regionEntropy ω (shellRegion Aᶜ x₀ r R)

end

end HaagEntropic


