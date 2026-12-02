-- Prove2me | Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
-- name    : UnitaryProducts_Spectral_SinTheta
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:09:45.819617+00:00
-- url     : https://prove2.me/theorems/4371b456-e87c-54b9-bd32-f5a5090e1643
-- title:
--   Sin Theta
-- statement:
--   Definitions and structural lemmas for Sin Theta, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
section Projections
variable (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
open Classical in
/-- The indices whose eigenvalue lies in `S`. -/
noncomputable def idx (S : Set ℝ) : Finset (Fin d) := univ.filter fun i ↦ ev i ∈ S
open Classical in
/-- The orthogonal projection onto the eigenvectors `b i` with `ev i ∈ S`. -/
noncomputable def proj (S : Set ℝ) : (EuclideanSpace ℂ (Fin d)) →L[ℂ] (EuclideanSpace ℂ (Fin d)) :=
  ∑ i ∈ idx ev S, InnerProductSpace.rankOne ℂ (b i) (b i)
variable {T : (EuclideanSpace ℂ (Fin d)) →L[ℂ] (EuclideanSpace ℂ (Fin d))}
open Classical in
/-- `T` is diagonal in the orthonormal basis `b` with eigenvalues `ev`. -/
def IsDiag (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ) (T :
    (EuclideanSpace ℂ (Fin d)) →L[ℂ] (EuclideanSpace ℂ (Fin d))) : Prop :=
  ∀ j v, ⟪b j, T v⟫_ℂ = (ev j : ℂ) * ⟪b j, v⟫_ℂ
end Projections
open Classical in
/-- The spectral projector $P_S(A)$ of a Hermitian matrix onto its eigenvalues in `S` (§2.2):
the matrix of `proj` in the eigenvector basis. As the indices with eigenvalue in `S` form whole
eigenspaces, it does not depend on the choice of that basis. -/
noncomputable def specProj {A : 𝕄} (hA : A.IsHermitian) (S : Set ℝ) : 𝕄 :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm (proj hA.eigenvectorBasis hA.eigenvalues S)
open Classical in
/-- `A` has no eigenvalues in the collar `c < |λ - m| < c + δ`: the window $[m - c, m + c]$ is
separated by at least $\delta$ from the rest of the spectrum. -/
def HasGap {A : 𝕄} (hA : A.IsHermitian) (m c δ : ℝ) : Prop :=
  ∀ i, |hA.eigenvalues i - m| ≤ c ∨ c + δ ≤ |hA.eigenvalues i - m|
section Compressions
end Compressions
open Classical in
/-- The spectral projector $P_{[m-c, m+c]}(A)$ onto `[m - c, m + c]` (§2.2), as a map on all
matrices. It is `0` off the Hermitian matrices; every use passes a Hermitian matrix. -/
noncomputable def windowProj (m c : ℝ) (A : 𝕄) : 𝕄 :=
  if h : A.IsHermitian then specProj h (Metric.closedBall m c) else 0
end UnitaryProducts


