-- Prove2me | Definitions.hex_75.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderDeformationsBasisCount
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderDeformationsBasisCount
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T05:28:12.509627+00:00
-- url     : https://prove2.me/theorems/7575fdcc-4c28-5275-9578-20fd83efebe6
-- title:
--   Harris Taylor First Order Deformations Basis Count
-- statement:
--   Definitions and structural lemmas for Harris Taylor First Order Deformations Basis Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorFirstOrderDeformationsBasisCount.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumProjSingle
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_11.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsDeRhamPairingStatement
import Definitions.hex_0f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationLiftDeterminesModFilStatement
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderHodgeEqKodairaSpencerGraphStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRealiseKodairaSpencerDirectionStatement
import Definitions.hex_89.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorKodairaSpencerDirectionsDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
namespace GlobalTheory.HTCount
end GlobalTheory.HTCount


