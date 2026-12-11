-- Prove2me | Definitions.hex_fd.hex_3d.Def_SingularityLab_C2Context_Geometry_C2HPUnitRicci
-- name    : SingularityLab_C2Context_Geometry_C2HPUnitRicci
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:22:58.545618+00:00
-- url     : https://prove2.me/theorems/fd3da4aa-a66d-52f7-a644-350a66118a44
-- title:
--   The original unit-timelike Hawking–Penrose Ricci condition
-- statement:
--   At every spacetime point, every unit timelike vector in the Hawking–Penrose convention satisfies
--   $$g_{\mathrm{HP}}(v,v)=1\quad\Longrightarrow\quad\operatorname{Ric}_{\mathrm{HP}}(v,v)\le0.$$
--   The quantifier has no future-orientation restriction and uses the actual metric and Ricci tensors in the retained convention layer.
--
--   This bundle defines that original-unit predicate for use in the geometric endpoint statements.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HPUnitRicci.lean, retained declarations within lines 61–65. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HPUnitRicci.lean#L61-L65. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2HPUnitRicci.lean#L61-L65 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_3a.hex_fc.Def_SingularityLab_C2Context_Geometry_C2HPConvention




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The original HP p539 unit-timelike premise, with NO orientation restriction.
The HP metric and HP Ricci are the actual constructions from C2HPConvention. -/
def C2HPUnitTimelikeRicci : Prop :=
  ∀ (p : X) (v : E), (S.met p).hpG (chartAt E p p) v v = 1 →
    (S.met p).hpRicci (chartAt E p p) v v ≤ 0























end LorentzSpacetimeC2
end SingularityLab.Geometry


