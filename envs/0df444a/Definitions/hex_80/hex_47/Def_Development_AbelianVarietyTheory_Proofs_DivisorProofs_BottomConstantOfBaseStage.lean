-- Prove2me | Definitions.hex_80.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomConstantOfBaseStage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomConstantOfBaseStage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:27:31.551204+00:00
-- url     : https://prove2.me/theorems/8047e307-b1ec-5522-8f16-38f078418088
-- title:
--   Bottom Constant Of Base Stage
-- statement:
--   Definitions and structural lemmas for Bottom Constant Of Base Stage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomConstantOfBaseStage.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_3e.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomStageTransportSameConstantsStatement
import Definitions.hex_88.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomLatticeChangeConstantsAwayUnitStatement
import Definitions.hex_3a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomFramesChangeStageZeroStatement
import Definitions.hex_c4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTowerConstantsDifferByFactorStatement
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
namespace GlobalTheory.SqTower
end GlobalTheory.SqTower
end


