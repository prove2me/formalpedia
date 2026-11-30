-- Prove2me | Definitions.hex_8d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerNormInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerNormInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:45:41.373869+00:00
-- url     : https://prove2.me/theorems/8d311b38-b48b-54f3-b75d-6810511aa28b
-- title:
--   Twisted Centralizer Norm Invariant
-- statement:
--   Definitions and structural lemmas for Twisted Centralizer Norm Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerNormInvariant.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
namespace GlobalTheory.LKMid.TwCent
open GlobalTheory.LKMid
variable {H : Type} [Group H] (θ : H →* H)
end GlobalTheory.LKMid.TwCent


