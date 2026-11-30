-- Prove2me | Definitions.hex_cd.hex_61.Def_OAI_Combinatorics_MatchingPSD_TablePolynomials
-- name    : OAI_Combinatorics_MatchingPSD_TablePolynomials
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T03:50:41.58988+00:00
-- url     : https://prove2.me/theorems/cd61b7c3-5783-463c-8cef-8b2a75884ac6
-- title:
--   Average of a function over the elements satisfying a predicate
-- statement:
--   Let $X$ be a finite set and $P$ a predicate on $X$ with satisfying set $X_P = \{x \in X : P(x)\}$. The module defines the **predicate average**, the linear functional on $\mathbb{R}^X$ given by
--
--   $$
--   \mathbb{E}_P[f] = \frac{1}{|X_P|} \sum_{x \in X_P} f(x) \qquad (f : X \to \mathbb{R}),
--   $$
--
--   the mean of $f$ over the elements satisfying $P$, i.e. the conditional expectation of $f(x)$ given $P(x)$ for a uniformly random $x \in X$. If $P$ holds for at least one element and $f$ takes the constant value $c$ on $X_P$, then $\mathbb{E}_P[f] = c$.
--
--   Applied with $X$ the perfect matchings of a paired vertex set and $P(M)$ the statement that $M$ has a prescribed color table under a fixed 3-coloring, $\mathbb{E}_P[f]$ is the average of $f$ over a table class. For $f$ a polynomial of degree at most $d$ in the edge indicators, these class averages are given, for every table that actually occurs, by one polynomial of degree at most $d$ evaluated at the three cross-color edge counts of the table.
--
--   **Formalization Note** The definition is `predicateAverage P := (Fintype.card {x // P x})⁻¹ • ∑ x, if P x then LinearMap.proj x else 0`, a linear map `(X → ℝ) →ₗ[ℝ] ℝ`, with classical decidability. Because Lean sets $0^{-1} = 0$, the predicate average is the zero functional when no element satisfies $P$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/TablePolynomials.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/TablePolynomials.lean by skeleton subtraction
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
import Definitions.hex_b5.hex_31.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression
import Definitions.hex_c8.hex_c2.Def_OAI_Combinatorics_MatchingPSD_PolynomialSpaces
import Definitions.hex_a2.hex_cb.Def_OAI_Combinatorics_MatchingPSD_FiberAverages
import Definitions.hex_29.hex_cb.Def_OAI_Combinatorics_MatchingPSD_ScalarSmoothing
import Definitions.hex_8c.hex_c8.Def_OAI_Combinatorics_MatchingPSD_EdgeMonomials
import Definitions.hex_7f.hex_9c.Def_OAI_Combinatorics_MatchingPSD_PartialColorings
import Definitions.hex_a5.hex_b0.Def_OAI_Combinatorics_MatchingPSD_TableCoordinates

namespace OAI

universe u_1 u_2 u_3 u_4

namespace MatchingSmoothing
attribute [local instance] Classical.propDecidable
section PredicateAverage
variable {X : Type u_1} [Fintype X]

noncomputable def predicateAverage (P : X → Prop) : (X → ℝ) →ₗ[ℝ] ℝ :=
  (Fintype.card {x // P x} : ℝ)⁻¹ •
    ∑ x, if P x then LinearMap.proj x else 0

end PredicateAverage
end MatchingSmoothing

namespace MatchingSmoothing
attribute [local instance] Classical.propDecidable
section ReynoldsAverage
variable {V : Type u_2} {C : Type u_3} [Fintype V]

end ReynoldsAverage

section TablePolynomial
variable {H : Type u_4} [Fintype H] [DecidableEq H]

end TablePolynomial
end MatchingSmoothing

end OAI


