-- Prove2me | Definitions.hex_9b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationIntertwines
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationIntertwines
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:11:04.347719+00:00
-- url     : https://prove2.me/theorems/9b384e8d-fc72-5505-b45d-d681b2814a0d
-- title:
--   Model Evaluation Intertwines
-- statement:
--   Definitions and structural lemmas for Model Evaluation Intertwines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelEvaluationIntertwines.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionFirst
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_b2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesAdmissible
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinEqOfEqOn
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorInverseLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval GlobalTheory.WeilTr
noncomputable section
namespace GlobalTheory.DblTr
end GlobalTheory.DblTr


