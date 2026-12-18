-- Prove2me | Definitions.hex_4f.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermPolynomialDatumFirst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermPolynomialDatumFirst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:10.374992+00:00
-- url     : https://prove2.me/theorems/4f15c5cb-7801-5ae6-811c-6f01cbed38af
-- title:
--   Constant Term Polynomial Datum First
-- statement:
--   Definitions and structural lemmas for Constant Term Polynomial Datum First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermPolynomialDatumFirst.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_7a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLatticeStatement
import Definitions.hex_f8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentIntegralAdaptedPlaneStatement
import Definitions.hex_19.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLocalVectorInvarianceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CtTypLoc
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
end GlobalTheory.CtTypLoc


