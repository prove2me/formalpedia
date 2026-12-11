-- Prove2me | Definitions.hex_e3.hex_e4.Def_SingularityLab_C2Context_Geometry_C2HPGlobalBridge
-- name    : SingularityLab_C2Context_Geometry_C2HPGlobalBridge
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:22:34.683205+00:00
-- url     : https://prove2.me/theorems/e3e475ff-d7df-5ffc-8172-06172597f8da
-- title:
--   Causal disconnection by a set and the no-compact-disconnection condition
-- statement:
--   Given a set $K$, causal disconnection by $K$ is witnessed by two escaping endpoint sequences with the specified chronological relation, such that every prescribed actual causal connector between the corresponding endpoints meets $K$.
--
--   The no-compact-disconnection predicate negates this possibility for every compact set $K$. These definitions describe the causal obstruction that the separately stated causal-core theorem rules out.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HPGlobalBridge.lean, retained declarations within lines 28–38. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HPGlobalBridge.lean#L28-L38. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_d0.hex_21.Def_SingularityLab_C2Context_Geometry_C2HPComplete
import Definitions.hex_0d.hex_18.Def_SingularityLab_C2Context_Geometry_C2Q3Spec




set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A compact set causally disconnects the actual C² curve class. -/
def C2CausalDisconnectionBy (K : Set X) : Prop :=
  ∃ p q : ℕ → X,
    Tendsto p atTop (cocompact X) ∧ Tendsto q atTop (cocompact X) ∧
      (∀ n, S.C2Chron (p n) (q n)) ∧
      ∀ n (c : ℝ → X) (a b : ℝ), S.C2CausalCurveOn c a b →
        c a = p n → c b = q n → ∃ t ∈ Icc a b, c t ∈ K

/-- No compact set causally disconnects the actual C² curve class. -/
def C2NoCompactCausalDisconnection : Prop :=
  ∀ K : Set X, IsCompact K → ¬ S.C2CausalDisconnectionBy K







end LorentzSpacetimeC2

end SingularityLab.Geometry


