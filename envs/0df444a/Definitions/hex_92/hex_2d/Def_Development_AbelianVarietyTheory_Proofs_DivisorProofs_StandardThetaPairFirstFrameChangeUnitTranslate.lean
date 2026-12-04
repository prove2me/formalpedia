-- Prove2me | Definitions.hex_92.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaPairFirstFrameChangeUnitTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaPairFirstFrameChangeUnitTranslate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:45:18.605891+00:00
-- url     : https://prove2.me/theorems/922d50b7-55b6-5a41-b6fe-c7fe112cabbb
-- title:
--   Standard Theta Pair First Frame Change Unit Translate
-- statement:
--   Definitions and structural lemmas for Standard Theta Pair First Frame Change Unit Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardThetaPairFirstFrameChangeUnitTranslate.lean

import Mathlib
import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.frameChangeUnitDeterminant
open Formalism.IndefR.Datum
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
end GlobalTheory.frameChangeUnitDeterminant
namespace GlobalTheory.frameChangeUnitDeterminant
open Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
end GlobalTheory.frameChangeUnitDeterminant
namespace GlobalTheory.frameChangeUnitDeterminant
open Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
end GlobalTheory.frameChangeUnitDeterminant
namespace GlobalTheory.frameChangeUnitDeterminant
open Formalism.IndefR.Datum
end GlobalTheory.frameChangeUnitDeterminant
end


