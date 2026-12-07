-- Prove2me | Definitions.hex_bf.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFunctionalTripleSchwartzEvaluationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFunctionalTripleSchwartzEvaluationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:39.391599+00:00
-- url     : https://prove2.me/theorems/bf231144-cd3c-58bf-8cdc-e7ce0e3d56f5
-- title:
--   Local Functional Triple Schwartz Evaluation Statement
-- statement:
--   Definitions and structural lemmas for Local Functional Triple Schwartz Evaluation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFunctionalTripleSchwartzEvaluationStatement.lean

import Mathlib
import Definitions.hex_69.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFunctionalTripleSchwartzEvaluation
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_fa.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptQ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


