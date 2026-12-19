-- Prove2me | Definitions.hex_9a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationInduction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationInduction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T12:53:51.144111+00:00
-- url     : https://prove2.me/theorems/9ae2bd18-ae24-588a-94de-496d8fe1d8fe
-- title:
--   Adapted Evaluation Induction
-- statement:
--   Definitions and structural lemmas for Adapted Evaluation Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationInduction.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_bc.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMovesYByIotaAndXStatement
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationPairRelationStatement
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedEvaluationReductionStatement
import Definitions.hex_08.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseInverseFormulaStatement
import Definitions.hex_b2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseAdditiveStatement
import Definitions.hex_99.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseRationalValueStatement
import Definitions.hex_96.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseNontrivialCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IsoNonzero
end GlobalTheory.IsoNonzero


