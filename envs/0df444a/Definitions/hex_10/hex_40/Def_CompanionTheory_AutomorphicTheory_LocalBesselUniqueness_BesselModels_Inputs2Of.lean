-- Prove2me | Definitions.hex_10.hex_40.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs2Of
-- name    : CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs2Of
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:42:20.41024+00:00
-- url     : https://prove2.me/theorems/1040aa8d-b418-59a7-b108-bdbb5d09369b
-- title:
--   Inputs2 Of
-- statement:
--   Definitions and structural lemmas for Inputs2 Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/Inputs2Of.lean

import Definitions.hex_22.hex_d1.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AmplitudeOrbitalIntegral
import Definitions.hex_d6.hex_41.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGapConstantLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.Lime.BM
def Inputs2 : Prop := Formalism.FourierDecayAlt.ThreeDimData.DecLow ∧ Formalism.FourierDecayAlt.ThreeDimData.DecInf ∧ PI.KFinSmooth ∧ UniqGap
end CompanionTheory.Lime.BM


