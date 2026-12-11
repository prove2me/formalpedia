-- Prove2me | Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
-- name    : SingularityLab_C2Context_Geometry_C2CompactProp
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:13:41.746473+00:00
-- url     : https://prove2.me/theorems/22da3f14-9796-56bb-8a81-f846f93090c9
-- title:
--   A maximal geodesic family parameterized by chart initial data
-- statement:
--   Given an initial chart, an affine initial time and a pair of chart position and chart velocity coordinates, the family curve is the actual chosen maximal geodesic through the corresponding spacetime point with the velocity transported by the actual tangent chart transition.
--
--   This construction supplies the angularly perturbed initial-value family used by the point-cone definitions.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2CompactProp.lean, retained declarations within lines 59–62. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2CompactProp.lean#L59-L62. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) (e₀ : OpenPartialHomeomorph X E) (t₀ : ℝ)

/-- (Construction) **the compact-segment family**: the maximal space-time geodesic with initial
point `e₀.symm z.1` and `e₀`-velocity `z.2` at `t₀`. -/
noncomputable def famC (z : E × E) : ℝ → X :=
  S.maxGeo (e₀.symm z.1) (trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2) t₀





variable {S e₀ t₀}



























end LorentzSpacetimeC2

end SingularityLab.Geometry


