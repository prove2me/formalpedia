-- Prove2me | Definitions.hex_43.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalContinuousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalContinuousStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:15:32.2314+00:00
-- url     : https://prove2.me/theorems/43b8a174-f6ef-5114-9efe-830d8176c423
-- title:
--   Levi Embedding Local Continuous Statement
-- statement:
--   Definitions and structural lemmas for Levi Embedding Local Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingLocalContinuousStatement.lean

import Mathlib
import Definitions.hex_e3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalContinuous
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv


