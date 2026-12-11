-- Prove2me | Definitions.hex_d0.hex_21.Def_SingularityLab_C2Context_Geometry_C2HPComplete
-- name    : SingularityLab_C2Context_Geometry_C2HPComplete
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:19:17.946363+00:00
-- url     : https://prove2.me/theorems/d0216b7b-5a8d-5dac-9d6b-ea9d64a37a3f
-- title:
--   Local C² spacelike hypersurface data
-- statement:
--   A three-dimensional local parameterization is spacelike at its chosen point when its actual chart reading is C² there and the same spacetime metric is positive on every nonzero parameter tangent vector, with the required local chart-domain condition.
--
--   Only this local geometric predicate is retained here. It is the local component of the later actual embedded compact hypersurface definition.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HPComplete.lean, retained declarations within lines 28–33. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HPComplete.lean#L28-L33. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_4a.hex_fa.Def_SingularityLab_C2Context_Geometry_SG32Spec




set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- Local actual C² spacelike chart data at a point of a candidate hypersurface. -/
def C2SpacelikeHypersurfaceAt (σ : (Fin 3 → ℝ) → X) (u₀ : Fin 3 → ℝ) : Prop :=
  (∀ᶠ u in 𝓝 u₀, σ u ∈ (chartAt E (σ u₀)).source) ∧
    ContDiffAt ℝ 2 (SG32Spec.surfRead (E := E) σ u₀) u₀ ∧
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      0 < SG32Spec.gBase S σ u₀ (SG32Spec.surfTan σ u₀ w) (SG32Spec.surfTan σ u₀ w))









end LorentzSpacetimeC2

end SingularityLab.Geometry


