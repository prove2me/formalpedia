-- Prove2me | Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
-- name    : SingularityLab_C2Context_Geometry_C2ConjDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:15:42.273478+00:00
-- url     : https://prove2.me/theorems/8f495ae1-8666-54ec-ade1-77708c1a4e59
-- title:
--   Conjugate points along an actual C² geodesic
-- statement:
--   The retained conjugacy predicate is expressed using an actual Jacobi field along the displayed spacetime geodesic on its displayed domain, with the prescribed endpoint vanishing and nontriviality conditions.
--
--   This supplies the geometric meaning of a conjugate pair in the causal-core statements.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2ConjDefs.lean, retained declarations within lines 46–50. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2ConjDefs.lean#L46-L50. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]







namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- **Point-point conjugacy along an actual `C²` geodesic** (same content as the smooth
`LorentzSpacetime.IsConjugateAlong`). -/
def IsConjugateAlong (γ : ℝ → X) (I : Set ℝ) (a b : ℝ) : Prop :=
  S.IsSpacetimeGeodesic γ I ∧ a ∈ I ∧ b ∈ I ∧ a < b ∧
    ∃ J : ℝ → E, S.IsJacobiAlong γ J I ∧ J a = 0 ∧ S.covDA γ J a ≠ 0 ∧ J b = 0



end LorentzSpacetimeC2

end SingularityLab.Geometry


