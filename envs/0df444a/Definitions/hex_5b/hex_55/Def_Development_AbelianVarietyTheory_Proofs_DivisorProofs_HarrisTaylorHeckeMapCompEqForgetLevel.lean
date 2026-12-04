-- Prove2me | Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHeckeMapCompEqForgetLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHeckeMapCompEqForgetLevel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T22:55:17.665558+00:00
-- url     : https://prove2.me/theorems/5b557035-1bf3-511b-abcb-43578a9ec91f
-- title:
--   Harris Taylor Hecke Map Comp Eq Forget Level
-- statement:
--   Definitions and structural lemmas for Harris Taylor Hecke Map Comp Eq Forget Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorHeckeMapCompEqForgetLevel.lean

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_48.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackComp
import Definitions.hex_56.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeTranslateHarrisTaylorPullbackBaseStatement
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorInverseHeckeTranslatesForgetLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
namespace GlobalTheory.UPel.HT.Hecke
end GlobalTheory.UPel.HT.Hecke


