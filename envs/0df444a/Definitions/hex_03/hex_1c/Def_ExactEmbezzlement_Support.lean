-- Prove2me | Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
-- name    : ExactEmbezzlement_Support
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:42.387994+00:00
-- url     : https://prove2.me/theorems/031c079e-5829-553d-817f-30f5d9b7daff
-- title:
--   Support projections $s(\omega)$, compressions $PMP$, $QMQ$, cyclic and separating vectors
-- statement:
--   Let $A\subseteq B(H)$ (typically a von Neumann algebra $M$ or its commutant $M'$) and $\psi\in H$ with marginal $\omega=\langle(\cdot)\psi,\psi\rangle$. The **support projection** of $\omega$ on $A$ is
--   $$s(\omega)=1-\sup\{X\in A:\ X=X^2=X^*,\ \omega(X)=0\},$$
--   i.e. the orthogonal projection onto the orthogonal complement of the closed span of the ranges of those projections. We write $P=s(\omega)$ on $M$, $P'$ for the support on $M'$, and $Q=PP'$, whose range is $PH\cap P'H$.
--
--   For a closed subspace $L=PH$ the **compression** of $X\in B(H)$ is $PXP$ regarded as an operator on $L$; $PAP$ is the set of compressions of elements of $A$, and $PRP=(I_d\otimes P)R(I_d\otimes P)$ has blocks $PR_{ij}P$. A vector $\psi$ is **separating** for $A$ if $X\in A$, $X\psi=0$ imply $X=0$, **cyclic** if $A\psi$ is dense, and $\omega$ is **faithful** on $A$ if $\omega(X^*X)=0$ forces $X=0$ for $X\in A$. Finally $UXU^*$ denotes conjugation by a unitary $U$ between Hilbert spaces.
--
--   These are the objects through which the paper reduces to faithful marginals (Propositions 2.10, 2.11) and states its self-tests (Theorems 3.5, 3.6).
--
--   **Formalization Note** The vector $\psi$, viewed in a compressed space $L$, is its orthogonal projection onto $L$ (equal to $\psi$ when $L$ is the range of a support projection).
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, p. 8 (support projection), pp. 12-13 (compressions), p. 21 (Q)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

/-!
Support projections of vector states and compressions (Harris, arXiv:2605.22713v2, p. 8,
pp. 12-13, p. 21).

* `s(ω) = 1 − sup{X ∈ A : X = X² = X^*, ω(X) = 0}` (p. 8). The supremum of a family of
  projections is the projection onto the closed span of their ranges, so `s(ω)` is the
  orthogonal projection onto the orthogonal complement of `nullSubspace A ψ`, the span of the
  ranges of the projections `X ∈ A` with `ω(X) = 0` (a span and its closure have the same
  orthogonal complement).
* For a closed subspace `L` (the range of a projection `P`), the compression `PXP`, regarded as
  an operator on `PH = L`, is `compress L X`; `PMP` is `compressSet L M`; for a block matrix,
  `PRP := (I_d ⊗ P) R (I_d ⊗ P)` has blocks `P R_ij P` (`compressMat`).
* `Q = PP'`, the product of the commuting support projections of `ω` on `A` and of `ω'` on the
  commutant `A'`, is the projection onto `PH ∩ P'H`; `QH` is `qSubspace A ψ`.
-/

namespace ExactEmbezzlement

open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The span of the ranges of all projections `X ∈ A` with `ω(X) = ⟨Xψ, ψ⟩ = 0`. -/
def nullSubspace (A : Set (H →L[ℂ] H)) (ψ : H) : Submodule ℂ H :=
  ⨆ (X : H →L[ℂ] H) (_ : X ∈ A ∧ IsStarProjection X ∧ marginal ψ X = 0), LinearMap.range (X : H →ₗ[ℂ] H)

/-- The range of the support projection `s(ω)` of the marginal `ω = ⟨(·)ψ, ψ⟩` on `A`. -/
def supportSubspace (A : Set (H →L[ℂ] H)) (ψ : H) : Submodule ℂ H := (nullSubspace A ψ)ᗮ

instance supportSubspace.completeSpace (A : Set (H →L[ℂ] H)) (ψ : H) :
    CompleteSpace (supportSubspace A ψ) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

/-- The support projection `s(ω) = 1 − sup{X ∈ A : X = X² = X^*, ω(X) = 0}` of the marginal
`ω = ⟨(·)ψ, ψ⟩` on `A` (p. 8). For `A = M` this is `P`, for `A = M'` it is `P'`. -/
noncomputable def supportProj (A : Set (H →L[ℂ] H)) (ψ : H) : H →L[ℂ] H :=
  (supportSubspace A ψ).starProjection

/-- `PH ∩ P'H`, the range of `Q = PP'`, where `P` (resp. `P'`) is the support projection of the
marginal of `ψ` on the von Neumann algebra `M` (resp. on its commutant `M'`). -/
def qSubspace (M : VonNeumannAlgebra H) (ψ : H) : Submodule ℂ H :=
  supportSubspace (M : Set (H →L[ℂ] H)) ψ ⊓ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ

instance qSubspace.completeSpace (M : VonNeumannAlgebra H) (ψ : H) :
    CompleteSpace (qSubspace M ψ) :=
  (IsClosed.inter (Submodule.isClosed_orthogonal _)
    (Submodule.isClosed_orthogonal _)).completeSpace_coe

/-- The projection `Q = PP'` as an operator on `H`. -/
noncomputable def qProj (M : VonNeumannAlgebra H) (ψ : H) : H →L[ℂ] H :=
  supportProj (M : Set (H →L[ℂ] H)) ψ * supportProj (M.commutant : Set (H →L[ℂ] H)) ψ

/-- The compression `PXP` of `X ∈ B(H)` to the closed subspace `L = PH`, as an operator on
`L`. -/
noncomputable def compress (L : Submodule ℂ H) [L.HasOrthogonalProjection] (X : H →L[ℂ] H) :
    L →L[ℂ] L :=
  L.orthogonalProjectionOnto ∘L X ∘L L.subtypeL

/-- `PAP = {PXP : X ∈ A}`, as a set of operators on `L = PH`. -/
def compressSet (L : Submodule ℂ H) [L.HasOrthogonalProjection] (A : Set (H →L[ℂ] H)) :
    Set (L →L[ℂ] L) :=
  compress L '' A

/-- `PRP = (I_d ⊗ P) R (I_d ⊗ P)` (equivalently `(P ⊗ I_d) T (P ⊗ I_d)` for Bob), the block
matrix `(P R_ij P)_{ij}` acting on `ℂ^d ⊗ PH`. -/
noncomputable def compressMat {d : ℕ} (L : Submodule ℂ H) [L.HasOrthogonalProjection]
    (R : BlockMat d H) : BlockMat d L :=
  fun i j => compress L (R i j)

/-- The vector `ψ` regarded as a vector of `L = PH` (its orthogonal projection onto `L`; for a
support projection `Pψ = ψ`, so this is `ψ` itself). -/
noncomputable def toSub (L : Submodule ℂ H) [L.HasOrthogonalProjection] (ψ : H) : L :=
  L.orthogonalProjectionOnto ψ

/-- Conjugation `X ↦ U X U^*` of an operator on `K₁` by a unitary `U : K₁ → K₂`. -/
def conjBy {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] (U : K₁ ≃ₗᵢ[ℂ] K₂) (X : K₁ →L[ℂ] K₁) :
    K₂ →L[ℂ] K₂ :=
  (U.toContinuousLinearEquiv : K₁ →L[ℂ] K₂) ∘L X ∘L (U.symm.toContinuousLinearEquiv : K₂ →L[ℂ] K₁)

/-- `ψ` is separating for `A`: `X ∈ A` and `Xψ = 0` imply `X = 0`. -/
def IsSeparating (A : Set (H →L[ℂ] H)) (ψ : H) : Prop := ∀ X ∈ A, X ψ = 0 → X = 0

/-- `ψ` is cyclic for `A`: `Aψ = {Xψ : X ∈ A}` is dense in `H`. -/
def IsCyclic (A : Set (H →L[ℂ] H)) (ψ : H) : Prop := Dense ((fun X : H →L[ℂ] H => X ψ) '' A)

/-- The marginal `ω = ⟨(·)ψ, ψ⟩` is faithful on `A`: `ω(X^* X) = 0` with `X ∈ A` forces
`X = 0`. -/
def IsFaithful (A : Set (H →L[ℂ] H)) (ψ : H) : Prop :=
  ∀ X ∈ A, marginal ψ (star X * X) = 0 → X = 0

end

end ExactEmbezzlement


