-- Prove2me | Definitions.hex_55.hex_8f.Def_SingularityLab_C2Context_Geometry_C2OrientedTrappedFocal
-- name    : SingularityLab_C2Context_Geometry_C2OrientedTrappedFocal
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:23:44.153681+00:00
-- url     : https://prove2.me/theorems/558fc50f-da60-584b-afdc-fc949e512438
-- title:
--   Selected future null normals and strictly trapped surface-point data
-- statement:
--   The selected local data specify two distinct future null normal directions, their actual tangent/screen frame and the local surface reading at the chosen parameter point. A trapped-point object additionally records strict contraction of both null expansions in the source's conventions.
--
--   The directions, metric evaluations and surface derivatives belong to the same spacetime and the displayed local parameterization.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2OrientedTrappedFocal.lean, retained declarations within lines 28–45. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2OrientedTrappedFocal.lean#L28-L45. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_4a.hex_fa.Def_SingularityLab_C2Context_Geometry_SG32Spec
import Definitions.hex_0d.hex_18.Def_SingularityLab_C2Context_Geometry_C2Q3Spec




set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A choice of the two different future null normal rays at one local spacelike surface. -/
structure C2SelectedFutureNullPair where
  σ : (Fin 2 → ℝ) → X
  ellPlus : (Fin 2 → ℝ) → E
  ellMinus : (Fin 2 → ℝ) → E
  u₀ : Fin 2 → ℝ
  frame : Fin 2 → Fin 2 → ℝ
  plus_normal : IsNullNormalSurfaceAt S σ ellPlus u₀
  minus_normal : IsNullNormalSurfaceAt S σ ellMinus u₀
  orthonormal : IsOrthonormalTangent S σ u₀ frame
  plus_future : S.IsFutureVecC2 (σ u₀) (ellPlus u₀)
  minus_future : S.IsFutureVecC2 (σ u₀) (ellMinus u₀)
  different_rays : ∀ a : ℝ, 0 < a → ellMinus u₀ ≠ a • ellPlus u₀

/-- The two selected future expansions contract at the same local surface point. -/
structure C2SelectedFutureTrappedPoint extends C2SelectedFutureNullPair S where
  plus_contracting : nullExpansion S σ ellPlus u₀ frame < 0
  minus_contracting : nullExpansion S σ ellMinus u₀ frame < 0

variable {S}







end LorentzSpacetimeC2
end SingularityLab.Geometry


