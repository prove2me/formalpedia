-- Prove2me | Definitions.hex_7e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionCountNearPowersLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionCountNearPowersLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:46:41.30791+00:00
-- url     : https://prove2.me/theorems/7e633c32-4717-59cb-ac18-1cc33e7de766
-- title:
--   Small Section Count Near Powers Le
-- statement:
--   Definitions and structural lemmas for Small Section Count Near Powers Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallSectionCountNearPowersLe.lean

import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_d9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLeOfPolyAsymptotics
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelLogBallCountTendstoStatement
import Definitions.hex_af.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairBallsFiniteStatement
import Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLineBundleIsNefShiftOfNonnegStatement
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsBaseBundlesAndTrivialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr
namespace GlobalTheory.VolBr
end GlobalTheory.VolBr


