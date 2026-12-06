-- Prove2me | Definitions.hex_a4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecondStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecondStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:27.754327+00:00
-- url     : https://prove2.me/theorems/a4d55cca-ccc6-5870-89d6-fae1112dc263
-- title:
--   Levi Embedding Hyperbolic Second Statement
-- statement:
--   Definitions and structural lemmas for Levi Embedding Hyperbolic Second Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicSecondStatement.lean

import Mathlib
import Definitions.hex_9d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecond
import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC


