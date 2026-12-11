-- Prove2me | Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
-- name    : SingularityLab_C2Context_Geometry_C2CompactBase
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:13:17.460806+00:00
-- url     : https://prove2.me/theorems/5fb8143e-fa4c-5886-aca6-51f2f9ade975
-- title:
--   The chosen actual maximal affine-geodesic family and domain
-- statement:
--   For a point, an initial tangent vector and an affine initial parameter, choose the actual maximal geodesic whose existence has been proved. Its curve and its maximal parameter set are retained together.
--
--   The choices are backed by the proved initial-value existence theorem. This bundle defines those functions; it does not replace their actual domains by the whole real line.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2CompactBase.lean, retained declarations within lines 92–99. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2CompactBase.lean#L92-L99. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)





/-- (Construction) a maximal space-time geodesic with initial point `p`, preferred-chart
velocity `v` at `t₀` (choice from SG-19 `exists_maximal_spacetimeGeodesic`). -/
noncomputable def maxGeo (p : X) (v : E) (t₀ : ℝ) : ℝ → X :=
  Classical.choose (S.exists_maximal_spacetimeGeodesic p v t₀)

/-- (Construction) its maximal parameter domain. -/
noncomputable def maxDom (p : X) (v : E) (t₀ : ℝ) : Set ℝ :=
  Classical.choose (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))







end LorentzSpacetimeC2

end SingularityLab.Geometry


