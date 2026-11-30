-- Prove2me | Definitions.hex_21.hex_2e.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsApproximationValuations
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsApproximationValuations
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:26:04.832278+00:00
-- url     : https://prove2.me/theorems/212ed19e-688d-4aa4-80c6-5ab3f863cf5e
-- title:
--   Exists Approximation Valuations
-- statement:
--   Definitions and structural lemmas for Exists Approximation Valuations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsApproximationValuations.lean

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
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


