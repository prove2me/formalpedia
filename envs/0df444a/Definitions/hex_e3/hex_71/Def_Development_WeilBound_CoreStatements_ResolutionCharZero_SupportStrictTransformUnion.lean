-- Prove2me | Definitions.hex_e3.hex_71.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_SupportStrictTransformUnion
-- name    : Development_WeilBound_CoreStatements_ResolutionCharZero_SupportStrictTransformUnion
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T18:34:49.102612+00:00
-- url     : https://prove2.me/theorems/e371f941-2fac-5cd3-b80e-9c062e90d17d
-- title:
--   Support Strict Transform Union
-- statement:
--   Definitions and structural lemmas for Support Strict Transform Union, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/SupportStrictTransformUnion.lean

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_f3.hex_3f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_TransformedBoundaryComponents
import Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
namespace PositivityTheory.ResPlug.WeightsCompactStabilizer
open FunctorialResolution
def GTransform : Prop :=
  ∀ (X X₁ : Scheme.{0}) (π : X₁ ⟶ X) (Z D : X.IdealSheafData), IsLocallyNoetherian X → IsLocallyNoetherian X₁ →
    IsBlowup π Z →
    ((strictTransform π Z D).support : Set X₁) ∪ π.base ⁻¹' (Z.support : Set X) =
      π.base ⁻¹' (D.support : Set X) ∪ π.base ⁻¹' (Z.support : Set X)
end PositivityTheory.ResPlug.WeightsCompactStabilizer


