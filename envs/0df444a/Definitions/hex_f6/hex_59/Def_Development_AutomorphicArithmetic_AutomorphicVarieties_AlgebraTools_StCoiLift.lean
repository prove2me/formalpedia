-- Prove2me | Definitions.hex_f6.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_StCoiLift
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_StCoiLift
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:47:30.967696+00:00
-- url     : https://prove2.me/theorems/f6592614-70bd-5423-ad07-9c77df48e121
-- title:
--   St Coi Lift
-- statement:
--   Definitions and structural lemmas for St Coi Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/StCoiLift.lean

import Definitions.hex_8f.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InvAlg
import Definitions.hex_f4.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqLagIff
import Definitions.hex_fe.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IdemLiftComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct UpperTheory.V.AlgebraTools
section aux
variable {B E : Type} [CommRing B] [Ring E] [Algebra B E]
end aux


