-- Prove2me | Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageSeesawDictionaryTripleConditions
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageSeesawDictionaryTripleConditions
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T22:54:27.81548+00:00
-- url     : https://prove2.me/theorems/32166d91-e82a-5320-95ea-c6ee233ea8ae
-- title:
--   Tower Stage Seesaw Dictionary Triple Conditions
-- statement:
--   Definitions and structural lemmas for Tower Stage Seesaw Dictionary Triple Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerStageSeesawDictionaryTripleConditions.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_3b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartFrSgnFalseRigFr
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleFirstFiniteDatumRiggedFramesStatement
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleSecondFiniteDatumIsFiniteRigging
import Definitions.hex_7a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridSquareInfinityExponentGapLargeGridsStatement
import Definitions.hex_8f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageFinitePlacesUnramifiedOrSplit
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
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.StageDict
open GlobalTheory.ChainFr
end GlobalTheory.StageDict
end


