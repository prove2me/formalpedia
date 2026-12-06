-- Prove2me | Definitions.hex_1c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealTraceArchimedeanEmbeddingsNondegenerateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealTraceArchimedeanEmbeddingsNondegenerateStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T23:08:24.640475+00:00
-- url     : https://prove2.me/theorems/1cb2f2a4-b4c0-50f7-b4fc-53d30eb2c66d
-- title:
--   Real Trace Archimedean Embeddings Nondegenerate Statement
-- statement:
--   Definitions and structural lemmas for Real Trace Archimedean Embeddings Nondegenerate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealTraceArchimedeanEmbeddingsNondegenerateStatement.lean

import Mathlib
import Definitions.hex_a4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealTraceArchimedeanEmbeddingsNondegenerate
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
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
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


