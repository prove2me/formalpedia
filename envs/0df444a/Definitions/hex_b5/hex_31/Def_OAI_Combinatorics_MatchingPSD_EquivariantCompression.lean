-- Prove2me | Definitions.hex_b5.hex_31.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression
-- name    : OAI_Combinatorics_MatchingPSD_EquivariantCompression
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T03:38:33.161741+00:00
-- url     : https://prove2.me/theorems/b531a1b8-6f09-4b54-8ec1-a42b4cb3bb92
-- title:
--   Permutations of coordinates as isometries of $\ell^2(X)$
-- statement:
--   Let $X$ be a finite set and let $\ell^2(X) = \mathbb{R}^X$ carry the Euclidean inner product $\langle u, v\rangle = \sum_{x \in X} u(x) v(x)$. For a permutation $e$ of $X$, the module defines the linear isometric isomorphism $\Pi_e : \ell^2(X) \to \ell^2(X)$ that permutes coordinates,
--
--   $$
--   (\Pi_e v)(x) = v\bigl(e^{-1}(x)\bigr) \qquad (v \in \ell^2(X),\ x \in X),
--   $$
--
--   so the value of $v$ at $y$ is moved to position $e(y)$. It preserves the Euclidean norm and satisfies $\Pi_{e e'} = \Pi_e \Pi_{e'}$. A matrix $A$ indexed by $X \times X$ commutes with $\Pi_e$ exactly when $A(e(x), e(y)) = A(x, y)$ for all $x, y \in X$.
--
--   These isometries are the form in which symmetry enters the spectral arguments: taking $X$ to be the set of perfect matchings and $e$ a relabelling of matchings, one shows that the compression of an equivariant operator to a relabelling-invariant subspace is again equivariant, so its eigenspaces are invariant under all relabellings.
--
--   **Formalization Note** The definition is `permIso e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e` on `EuclideanSpace ℝ X`, together with its evaluation lemma `permIso_apply`: `permIso e v x = v (e.symm x)`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/EquivariantCompression.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/EquivariantCompression.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the MatchingPSD mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_48.hex_0c.Def_MatchingPSD
import Definitions.hex_52.hex_79.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts
import Definitions.hex_f7.hex_d2.Def_OAI_Combinatorics_MatchingPSD_Pairings
import Definitions.hex_b7.hex_44.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension
import Definitions.hex_71.hex_99.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts
import Definitions.hex_e0.hex_2f.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices
import Definitions.hex_75.hex_3e.Def_OAI_Combinatorics_MatchingPSD_TensorBounds
import Definitions.hex_32.hex_98.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities
import Definitions.hex_49.hex_0f.Def_OAI_Combinatorics_MatchingPSD_TableMoments
import Definitions.hex_b8.hex_9e.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels
import Definitions.hex_d5.hex_45.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence
import Definitions.hex_e0.hex_1a.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction

namespace OAI

universe u_1 u_2 u_3

namespace MatchingSmoothing
namespace Pairing
variable {V : Type u_1}

end Pairing

open scoped RealInnerProductSpace
section EuclideanPermutations
variable {X : Type u_2} [Fintype X]

noncomputable def permIso (e : Equiv.Perm X) :
    EuclideanSpace ℝ X ≃ₗᵢ[ℝ] EuclideanSpace ℝ X :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

@[simp] lemma permIso_apply (e : Equiv.Perm X) (v : EuclideanSpace ℝ X) (x : X) :
    permIso e v x = v (e.symm x) := rfl

end EuclideanPermutations

section CompressionEquivariance
variable {E : Type u_3} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

end CompressionEquivariance
end MatchingSmoothing

end OAI


