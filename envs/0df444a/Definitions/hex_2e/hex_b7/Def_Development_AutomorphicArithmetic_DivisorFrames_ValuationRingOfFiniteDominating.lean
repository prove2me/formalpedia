-- Prove2me | Definitions.hex_2e.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationRingOfFiniteDominating
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ValuationRingOfFiniteDominating
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:27:12.926834+00:00
-- url     : https://prove2.me/theorems/2eb706ec-06a5-4978-a7be-f61c275c1529
-- title:
--   Valuation Ring Of Finite Dominating
-- statement:
--   Definitions and structural lemmas for Valuation Ring Of Finite Dominating, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ValuationRingOfFiniteDominating.lean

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


