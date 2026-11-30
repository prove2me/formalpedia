-- Prove2me | Definitions.hex_3e.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalPairing
-- name    : GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalPairing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:53:17.473012+00:00
-- url     : https://prove2.me/theorems/3e6a5344-fab2-426a-9562-32613e605fe7
-- title:
--   Statements Zonal Pairing
-- statement:
--   Definitions and structural lemmas for Statements Zonal Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/StatementsZonalPairing.lean

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
noncomputable section
def ZonalKernelPairing.Statement : Prop :=
  ∀ F H : Polynomial ℝ,
    (1 / 4) * ∫ c₁ in (-1 : ℝ)..1, ∫ c₂ in (-1 : ℝ)..1, zonalKernel c₁ c₂ * F.eval c₁ * H.eval c₂ =
      -(1 / 2) * uniformMean F.eval * uniformMean H.eval -
        (1 / 4) * ∫ c in (-1 : ℝ)..1, centredPrimitive F c * centredPrimitive H c / (1 - c ^ 2)
end
end GroundTheory.Heights₂.Heights.FlagBundles


