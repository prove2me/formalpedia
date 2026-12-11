-- Prove2me | Definitions.hex_c5.hex_1e.Def_SingularityLab_C2Context_Geometry_C2NormalDirectionCompactCover
-- name    : SingularityLab_C2Context_Geometry_C2NormalDirectionCompactCover
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:27:00.019466+00:00
-- url     : https://prove2.me/theorems/c51e452f-2d5c-5018-b911-2a1d29ac4aa9
-- title:
--   Hausdorff separation for the normalized direction total space
-- statement:
--   The retained proved instance establishes the stated Hausdorff separation property for the actual normalized-direction total space over its charted carrier.
--
--   This is a topological property of the previously constructed direction bundle, used to supply its required typeclass environment.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2NormalDirectionCompactCover.lean, retained declarations within lines 14–29. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2NormalDirectionCompactCover.lean#L14-L29. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_7c.hex_3c.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement
import Definitions.hex_c8.hex_72.Def_SingularityLab_C2Context_Geometry_C2DirectionSphereBundle



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The actual normalized tangent-direction bundle is Hausdorff. Points over different bases
are separated by projection; points over one base are separated in one actual local product. -/
instance c2DirectionSphereTotalSpace_t2Space :
    T2Space (C2DirectionSphereTotalSpace (E := E) (X := X)) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro q r hqr
  by_cases hp : q.proj = r.proj
  · let e : atlas E X := ⟨chartAt E q.proj, chart_mem_atlas E _⟩
    let T := (c2DirectionSphereLocalTriv e).toOpenPartialHomeomorph
    have hq : q ∈ T.source := mem_chart_source E _
    have hr : r ∈ T.source := by change r.proj ∈ (chartAt E q.proj).source; rw [← hp]; exact mem_chart_source E _
    have hne : T q ≠ T r := fun h => hqr (T.injOn hq hr h)
    exact (T.continuousAt hq).tendsto.disjoint (disjoint_nhds_nhds.mpr hne) (T.continuousAt hr)
  · exact ((c2DirectionSphereCore (E := E) (X := X)).continuous_proj.continuousAt).tendsto.disjoint
      (disjoint_nhds_nhds.mpr hp)
      ((c2DirectionSphereCore (E := E) (X := X)).continuous_proj.continuousAt)

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}



end LorentzSpacetimeC2
end SingularityLab.Geometry


