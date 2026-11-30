-- Prove2me | Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardTargetJumpsEqRank
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardTargetJumpsEqRank
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:06:46.72279+00:00
-- url     : https://prove2.me/theorems/29f8bfd3-1ea1-5990-8993-861e4bb5d932
-- title:
--   Card Target Jumps Eq Rank
-- statement:
--   Definitions and structural lemmas for Card Target Jumps Eq Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardTargetJumpsEqRank.lean

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.HTW.Model
def WA : WordData 3 where
  up i := i = 1
  sz i := if i = 2 then 3 else 10000
  b := 10000
  w := 3
  S := 1
  η := 1
  m := 1
  J1 i := if i = 1 then {10001, 0} else if i = 2 then {-4, 1} else {-10000, -1}
  J2 i := if i = 1 then {10001, 0} else if i = 2 then {-4} else {-10000, -1}
instance decThickWA : DecidablePred WA.thick := fun i => by unfold WordData.thick; infer_instance
def WB : WordData 2 where
  up i := i = 1
  sz i := if i = 1 then 5 else 100
  b := 100
  w := 5
  S := 1
  η := 1
  m := 1
  J1 i := if i = 1 then {6, 0} else {-100, 1}
  J2 i := if i = 1 then {6, 0} else {-100, -100, 1}
instance decThickWB : DecidablePred WB.thick := fun i => by unfold WordData.thick; infer_instance
def WC : WordData 2 where
  up i := i = 1
  sz _ := 500
  b := 500
  w := 1
  S := 1
  η := 1
  m := 1
  J1 i := if i = 1 then {501, 0} else {-500, 1}
  J2 i := if i = 1 then {501, 0} else {-500, 1}
end GlobalTheory.HTW.Model


