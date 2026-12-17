-- Prove2me | Definitions.hex_97.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCardSmallSectionsGeOfShiftNef
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCardSmallSectionsGeOfShiftNef
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:03:00.124849+00:00
-- url     : https://prove2.me/theorems/97e2aa56-7a34-5a5f-a7bc-f42e19944f7b
-- title:
--   Log Card Small Sections Ge Of Shift Nef
-- statement:
--   Definitions and structural lemmas for Log Card Small Sections Ge Of Shift Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCardSmallSectionsGeOfShiftNef.lean

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_5e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLogNcardSeminormBallOneGeStatement
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeminormBallFamilySectionBallsStatement
import Definitions.hex_af.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairBallsFiniteStatement
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelLogBallCountTendstoStatement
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


