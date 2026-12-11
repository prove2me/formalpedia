-- Prove2me | Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
-- name    : SingularityLab_C2Context_Geometry_C2RadialDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:14:21.363978+00:00
-- url     : https://prove2.me/theorems/12fed6b9-89d3-5427-b1b5-1333d6af61d3
-- title:
--   Future direction and future timelike curve predicates
-- statement:
--   The preferred-coordinate time vector is obtained from the spacetime's actual time-orientation field. Future-directed vectors are defined relative to that same field, and the retained curve predicate combines future timelike velocity with its actual C¹ and domain conditions.
--
--   These definitions supply the orientation used consistently by the causal and trapped-set interfaces.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2RadialDefs.lean, retained declarations within lines 101–112. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2RadialDefs.lean#L101-L112. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]





namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

























/-- The chart time field read in the preferred chart at `x`. -/
noncomputable def timeVecC2 (x : X) : E :=
  S.timeField (chartAt E x) (chart_mem_atlas E x) (chartAt E x x)

/-- Future-directed vector at `x` (preferred chart): `g(T, v) < 0`. -/
def IsFutureVecC2 (x : X) (v : E) : Prop :=
  (S.met x).g (chartAt E x x) (S.timeVecC2 x) v < 0

/-- `σ` is an actual `C¹` future-directed timelike curve on `[a,b]`. -/
def IsFutureTimelikeC1On (σ : ℝ → X) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ContinuousAt σ t ∧ ContDiffAt ℝ 1 (fun r => chartAt E (σ t) (σ r)) t ∧
    S.gA σ (vel σ) (vel σ) t < 0 ∧ S.IsFutureVecC2 (σ t) (vel σ t)

end LorentzSpacetimeC2

end SingularityLab.Geometry


