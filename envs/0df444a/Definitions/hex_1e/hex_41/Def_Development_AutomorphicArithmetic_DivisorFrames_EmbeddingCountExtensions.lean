-- Prove2me | Definitions.hex_1e.hex_41.Def_Development_AutomorphicArithmetic_DivisorFrames_EmbeddingCountExtensions
-- name    : Development_AutomorphicArithmetic_DivisorFrames_EmbeddingCountExtensions
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:34:10.453181+00:00
-- url     : https://prove2.me/theorems/1e41d043-4f05-5bbc-a6cf-6e3470ae3ef8
-- title:
--   Embedding Count Extensions
-- statement:
--   Definitions and structural lemmas for Embedding Count Extensions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/EmbeddingCountExtensions.lean

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_17.hex_f3.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsComplexExtensionCountable
import Definitions.hex_f8.hex_ec.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteOfFiniteExtensions
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical


