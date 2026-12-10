-- Prove2me | Definitions.hex_53.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportedWeilOperatorGroupVariable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportedWeilOperatorGroupVariable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T17:24:54.183924+00:00
-- url     : https://prove2.me/theorems/53429a5d-a1c3-5a50-85c0-dd03fb808f44
-- title:
--   Continuous Transported Weil Operator Group Variable
-- statement:
--   Definitions and structural lemmas for Continuous Transported Weil Operator Group Variable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousTransportedWeilOperatorGroupVariable.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_33.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFiniteDimFinitePartsWeilOperatorsStatement
import Definitions.hex_71.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorArchimedeanSliceSchwartzSeminormBounStatement
import Definitions.hex_45.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformTransportedWeilContinuousStatement
import Definitions.hex_a5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifoStatement
import Definitions.hex_04.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtCharSeriesCoefZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
namespace GlobalTheory.WeilCont
end GlobalTheory.WeilCont


