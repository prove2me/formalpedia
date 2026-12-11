-- Prove2me | Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
-- name    : SingularityLab_C2Context_Geometry_C2FlowDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:12:38.17097+00:00
-- url     : https://prove2.me/theorems/45dfcc1d-5c40-595b-894f-8a480f09fbc7
-- title:
--   The variation field of an actual two-parameter curve family
-- statement:
--   For an actual two-parameter family $F(s,t)$, its variation field at $t$ is the preferred-chart velocity of the curve $s\mapsto F(s,t)$ at $s=0$:
--   $$V_F(t)=\operatorname{vel}(s\mapsto F(s,t))(0).$$
--   The coordinate reading is taken at the actual point $F(0,t)$.
--
--   This definition supplies the actual variation field used by the angular geodesic constructions.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2FlowDefs.lean, retained declarations within lines 84–86. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2FlowDefs.lean#L84-L86. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)





end LorentzMetricC2







variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]





/-- The actual variation field of a two-parameter family `F s t`: `J(t) = vel (s ↦ F s t) 0`. -/
noncomputable def varField (F : ℝ → ℝ → X) (t : ℝ) : E :=
  vel (fun s => F s t) 0

end SingularityLab.Geometry


