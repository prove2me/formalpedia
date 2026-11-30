-- Prove2me | Definitions.hex_3f.hex_66.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction__MatchingAffineLift
-- name    : OAI_Combinatorics_MatchingPSD_SpectralContraction__MatchingAffineLift
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T13:15:47.337073+00:00
-- url     : https://prove2.me/theorems/3f66370a-2dd5-46c2-96fa-7e9ea0e14c98
-- title:
--   Compression of a linear operator to a subspace
-- statement:
--   Let $E$ be a finite-dimensional real inner product space, $A : E \to E$ a linear map and $W \subseteq E$ a linear subspace. The **compression** of $A$ to $W$ is the linear map $A_W : W \to W$ obtained by applying $A$ to vectors of $W$ and projecting the result orthogonally back onto $W$:
--
--   $$
--   A_W = P_W \circ A \circ \iota_W ,
--   $$
--
--   where $\iota_W : W \to E$ is the inclusion and $P_W : E \to W$ is the orthogonal projection onto $W$. Equivalently, $A_W$ is determined by $\langle x, A_W y\rangle = \langle x, A y\rangle$ for all $x, y \in W$; in an orthonormal basis of $E$ extending one of $W$, its matrix is the corresponding principal block of the matrix of $A$.
--
--   Compressions of symmetric operators are symmetric, and for symmetric $A$ one has $\operatorname{tr}(A_W^2) \le \operatorname{tr}(A^2)$. This allows the spectrum of an operator on a subspace, such as the space of high-degree functions on perfect matchings, to be controlled by the Hilbert–Schmidt norm of the operator on the whole space: if every eigenvalue of $A_W$ has multiplicity at least $m$, then each eigenvalue $c$ satisfies $m c^2 \le \operatorname{tr}(A^2)$.
--
--   **Formalization Note** The definition is `compression A W := W.orthogonalProjectionOnto ∘ₗ (A ∘ₗ W.subtype)`, an element of `Module.End ℝ W`. Finite-dimensionality of `E` provides the orthogonal projection onto the subspace `W`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/SpectralContraction.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/SpectralContraction.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the MatchingAffineLift mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_0e.hex_90.Def_MatchingAffineLift
import Definitions.hex_93.hex_b2.Def_OAI_Combinatorics_MatchingPSD_PSDEvaluation
import Definitions.hex_74.hex_ec.Def_OAI_Combinatorics_MatchingPSD_Model
import Definitions.hex_81.hex_20.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts__MatchingAffineLift
import Definitions.hex_b4.hex_e8.Def_OAI_Combinatorics_MatchingPSD_Pairings__MatchingAffineLift
import Definitions.hex_90.hex_a6.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension__MatchingAffineLift
import Definitions.hex_33.hex_14.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts__MatchingAffineLift
import Definitions.hex_58.hex_9b.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices__MatchingAffineLift
import Definitions.hex_dd.hex_a1.Def_OAI_Combinatorics_MatchingPSD_TensorBounds__MatchingAffineLift
import Definitions.hex_eb.hex_8c.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities__MatchingAffineLift
import Definitions.hex_e6.hex_2b.Def_OAI_Combinatorics_MatchingPSD_TableMoments__MatchingAffineLift
import Definitions.hex_c4.hex_8c.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels__MatchingAffineLift
import Definitions.hex_12.hex_e7.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence__MatchingAffineLift

namespace OAI

universe u_1 u_2

namespace MatchingSmoothing
open scoped RealInnerProductSpace
variable {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def compression (A : Module.End ℝ E) (W : Submodule ℝ E) :
    Module.End ℝ W := W.orthogonalProjectionOnto.toLinearMap.comp (A.comp W.subtype)

end MatchingSmoothing

end OAI


