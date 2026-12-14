-- Prove2me | Definitions.hex_64.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomConstantOfBottomPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomConstantOfBottomPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:49:11.721458+00:00
-- url     : https://prove2.me/theorems/649a49ad-af60-5b2d-8d03-be27326adae9
-- title:
--   Bottom Constant Of Bottom Pair
-- statement:
--   Definitions and structural lemmas for Bottom Constant Of Bottom Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomConstantOfBottomPair.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_4f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BottomExistsIntegrable
import Definitions.hex_20.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstSmul
import Definitions.hex_4e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleTransportSameRanksConstantsStatement
import Definitions.hex_b8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDefiniteBottomTripleTransferredFramesStatement
import Definitions.hex_13.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleConstantsEqOfSameLatticesStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.BotTransfer
end GlobalTheory.BotTransfer


