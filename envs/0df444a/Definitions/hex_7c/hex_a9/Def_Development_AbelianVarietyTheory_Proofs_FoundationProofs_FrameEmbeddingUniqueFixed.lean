-- Prove2me | Definitions.hex_7c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixed
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:01:06.498484+00:00
-- url     : https://prove2.me/theorems/7ca9733c-323a-5d0c-b890-51ff8181298b
-- title:
--   Frame Embedding Unique Fixed
-- statement:
--   Definitions and structural lemmas for Frame Embedding Unique Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrameEmbeddingUniqueFixed.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_ce.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormCmPrimeInertPrimeSignStatement
import Definitions.hex_f1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimeDvdMem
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
namespace GlobalTheory.InertParity.FiniteOrder
end GlobalTheory.InertParity.FiniteOrder


