-- Prove2me | Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqNsmulOfActs
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqNsmulOfActs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:24:55.595884+00:00
-- url     : https://prove2.me/theorems/b9c1de03-e993-5e70-a552-2df4e3e82f60
-- title:
--   Exists Eq Nsmul Of Acts
-- statement:
--   Definitions and structural lemmas for Exists Eq Nsmul Of Acts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqNsmulOfActs.lean

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_d6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulEqOfKillsTorsion
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtOverClosureIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
namespace GlobalTheory.LKGeo
end GlobalTheory.LKGeo


