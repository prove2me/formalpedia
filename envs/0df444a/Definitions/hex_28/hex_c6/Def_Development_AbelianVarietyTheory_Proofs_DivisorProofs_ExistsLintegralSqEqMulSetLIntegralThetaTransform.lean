-- Prove2me | Definitions.hex_28.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLintegralSqEqMulSetLIntegralThetaTransform
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLintegralSqEqMulSetLIntegralThetaTransform
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:41:29.909216+00:00
-- url     : https://prove2.me/theorems/28c6ca2d-9bd3-55ab-90b0-0cf46f1801aa
-- title:
--   Exists Lintegral Sq Eq Mul Set LIntegral Theta Transform
-- statement:
--   Definitions and structural lemmas for Exists Lintegral Sq Eq Mul Set LIntegral Theta Transform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLintegralSqEqMulSetLIntegralThetaTransform.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatVecIff
import Definitions.hex_a7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundDomainRationalPointsAdeleTupleFinitePoStatement
import Definitions.hex_1d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralRationalPairFundDomainEqIteratedStatement
import Definitions.hex_ae.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodingerStatement
import Definitions.hex_8f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAdelicThetaSumSchroedingerRationalPairInvariStatement
import Definitions.hex_f8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAdelicThetaSumSqParsevalSecondVariableStatement
import Definitions.hex_bf.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParsevalFundamentalDomainThetaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ThetaParseval
end GlobalTheory.ThetaParseval


