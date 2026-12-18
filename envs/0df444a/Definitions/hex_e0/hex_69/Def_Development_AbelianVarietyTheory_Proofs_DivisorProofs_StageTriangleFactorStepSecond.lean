-- Prove2me | Definitions.hex_e0.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepSecond
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepSecond
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T04:29:16.601952+00:00
-- url     : https://prove2.me/theorems/e069faae-5825-5f8e-bb9c-2258a821613d
-- title:
--   Stage Triangle Factor Step Second
-- statement:
--   Definitions and structural lemmas for Stage Triangle Factor Step Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageTriangleFactorStepSecond.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_ce.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTowerStageRankFactorizationStatement
import Definitions.hex_13.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStepFactorRatioUnitGaussSumQuotientStatement
import Definitions.hex_79.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialHeckeLFunctionSquareEqPrimitiveStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SqStep
end GlobalTheory.SqStep
end


