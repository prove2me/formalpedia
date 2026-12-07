-- Prove2me | Definitions.hex_36.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingEvaluationCompatibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingEvaluationCompatibleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:30:14.8548+00:00
-- url     : https://prove2.me/theorems/364c7ebc-27f6-537b-ae6c-3316fe952ab6
-- title:
--   Embedding Evaluation Compatible Statement
-- statement:
--   Definitions and structural lemmas for Embedding Evaluation Compatible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingEvaluationCompatibleStatement.lean

import Mathlib
import Definitions.hex_13.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingEvaluationCompatible
import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone GlobalTheory.EvZeroStd
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


