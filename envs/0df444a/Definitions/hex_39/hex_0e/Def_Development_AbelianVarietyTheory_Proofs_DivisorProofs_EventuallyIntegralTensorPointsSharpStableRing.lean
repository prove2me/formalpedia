-- Prove2me | Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:05:58.877507+00:00
-- url     : https://prove2.me/theorems/390ed6ec-0141-5ceb-885a-9abd5204255d
-- title:
--   Eventually Integral Tensor Points Sharp Stable Ring
-- statement:
--   Definitions and structural lemmas for Eventually Integral Tensor Points Sharp Stable Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralTensorPointsSharpStableRing.lean

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
namespace GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OrbFinAf


