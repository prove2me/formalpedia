-- Prove2me | Definitions.hex_d2.hex_ff.Def_SingularityLab_Geometry_C2HP1970AreaInitial
-- name    : SingularityLab_Geometry_C2HP1970AreaInitial
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:28:21.298806+00:00
-- url     : https://prove2.me/theorems/d2ff697d-2e87-5cfb-ac42-98503aa9781f
-- title:
--   The three actual geometric Hawking–Penrose initial alternatives
-- statement:
--   For one actual C² spacetime, the geometric initial predicate is the disjunction of existence of an actual embedded future trapped surface, existence of a point satisfying the all-direction/all-frame past-cone area-reconvergence predicate, and existence of an actual embedded compact spacelike hypersurface.
--
--   The nonempty and same-carrier conditions are supplied by those actual geometric types. Defining the disjunction does not assert that any one of its alternatives exists in an arbitrary spacetime.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HP1970GeometricInitial.lean, retained declarations within lines 24–29. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HP1970GeometricInitial.lean#L24-L29. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_e4.hex_a5.Def_SingularityLab_C2Context_Geometry_C2PointConeFrameInvariant




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- All light-cone directions and all legal physical null frames are tested.
The other two alternatives retain the same actual embedded compact carriers. -/
def C2HP1970AreaInitial : Prop :=
  Nonempty (C2EmbeddedFutureTrappedSurface S) ∨
    (∃ p : X, S.C2PastConeAreaReconvergenceAllFrames p) ∨
    Nonempty (C2EmbeddedCompactSpacelikeHypersurface S)

variable {S}





end LorentzSpacetimeC2
end SingularityLab.Geometry


