-- Prove2me | Definitions.hex_a7.hex_18.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_RecT
-- name    : Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_RecT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:17:15.105598+00:00
-- url     : https://prove2.me/theorems/a7182593-e995-586f-9e58-1ef48f8d227a
-- title:
--   Rec T
-- statement:
--   Definitions and structural lemmas for Rec T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/RecT.lean

import Definitions.hex_90.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConjBis
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
def UpperTheory.One.M.recT : UpperTheory.GalStar.RecNotion := fun h rc => UpperTheory.Zero.LLC.IsRecT h rc
def UpperTheory.One.M.Row : Prop := UpperTheory.GalStar.Row0b fun h rc => UpperTheory.Zero.LLC.IsRecT h rc


