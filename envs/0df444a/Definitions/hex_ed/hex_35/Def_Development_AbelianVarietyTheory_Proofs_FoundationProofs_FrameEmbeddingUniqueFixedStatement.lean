-- Prove2me | Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixedStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:14:11.11712+00:00
-- url     : https://prove2.me/theorems/ed35023f-9456-45ad-9d4f-01bf0d2bbd6d
-- title:
--   Frame Embedding Unique Fixed Statement
-- statement:
--   Definitions and structural lemmas for Frame Embedding Unique Fixed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrameEmbeddingUniqueFixedStatement.lean

import Mathlib
import Definitions.hex_7c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixed
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise


