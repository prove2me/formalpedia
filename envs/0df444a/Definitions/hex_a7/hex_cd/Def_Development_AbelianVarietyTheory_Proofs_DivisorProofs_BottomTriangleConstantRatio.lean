-- Prove2me | Definitions.hex_a7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleConstantRatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleConstantRatio
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T04:06:41.431061+00:00
-- url     : https://prove2.me/theorems/a7cda6a6-7c51-5277-b499-9d6eae3be8ba
-- title:
--   Bottom Triangle Constant Ratio
-- statement:
--   Definitions and structural lemmas for Bottom Triangle Constant Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleConstantRatio.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_4f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BottomExistsIntegrable
import Definitions.hex_f5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTrianglePolynomialSurjectionStatement
import Definitions.hex_c5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleIntegralsNeZeroStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ConstRatio
end GlobalTheory.ConstRatio


