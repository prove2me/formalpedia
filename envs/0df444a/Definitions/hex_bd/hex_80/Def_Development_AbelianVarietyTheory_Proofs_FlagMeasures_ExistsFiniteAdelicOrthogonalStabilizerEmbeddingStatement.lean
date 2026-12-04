-- Prove2me | Definitions.hex_bd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicOrthogonalStabilizerEmbeddingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicOrthogonalStabilizerEmbeddingStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:31:28.318583+00:00
-- url     : https://prove2.me/theorems/bd80ef1f-c511-5d12-8c16-21af52df8e4e
-- title:
--   Exists Finite Adelic Orthogonal Stabilizer Embedding Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Adelic Orthogonal Stabilizer Embedding Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFiniteAdelicOrthogonalStabilizerEmbeddingStatement.lean

import Mathlib
import Definitions.hex_6e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicOrthogonalStabilizerEmbedding
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct


