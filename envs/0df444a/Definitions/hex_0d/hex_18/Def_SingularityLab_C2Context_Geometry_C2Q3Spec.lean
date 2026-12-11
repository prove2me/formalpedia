-- Prove2me | Definitions.hex_0d.hex_18.Def_SingularityLab_C2Context_Geometry_C2Q3Spec
-- name    : SingularityLab_C2Context_Geometry_C2Q3Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:21:15.083012+00:00
-- url     : https://prove2.me/theorems/0d18b4f0-41b4-5c75-b08f-bcd4ded544fe
-- title:
--   An explicitly parameterized actual causal curve segment
-- statement:
--   A causal curve segment records real parameters $a\le b$ together with the actual finite piecewise future causal curve predicate on that segment.
--
--   This local segment interface supplies its own endpoints and parameter order, rather than assuming a separate global causal conclusion.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2Q3Spec.lean, retained declarations within lines 26–28. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2Q3Spec.lean#L26-L28. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs




set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A local actual C² causal curve with an explicitly recorded closed parameter segment. -/
def C2CausalCurveOn (c : ℝ → X) (a b : ℝ) : Prop :=
  a ≤ b ∧ S.IsPWFutureCausalC2 c a b



















end LorentzSpacetimeC2

end SingularityLab.Geometry


