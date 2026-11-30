-- Prove2me | Definitions.hex_8a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSmallTwistedDualJumpsEqRank
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSmallTwistedDualJumpsEqRank
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T22:58:12.167004+00:00
-- url     : https://prove2.me/theorems/8a5a9e29-c560-53b7-8818-5b5244e6199c
-- title:
--   Card Small Twisted Dual Jumps Eq Rank
-- statement:
--   Definitions and structural lemmas for Card Small Twisted Dual Jumps Eq Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSmallTwistedDualJumpsEqRank.lean

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HTW
open Formalism.BasicNotions Formalism.FrobeniusOrbits
section Count
variable {R : Ranks} (P : HCParam R) (j : Fin R.m) (s : Bool)
def twistedJump (y : ℤ) : ℤ :=
  if s then -(⌊P.e j⌋ + y + ((R.t : ℤ) + 1) / 2) else ⌊P.e j⌋ + y - ((R.t : ℤ) + 1) / 2
end Count
end GlobalTheory.HTW


