-- Prove2me | Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewTangentReduction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewTangentReduction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:41.794962+00:00
-- url     : https://prove2.me/theorems/e21c204f-9e63-5625-9045-a611caaae2ab
-- title:
--   Skew Tangent Reduction
-- statement:
--   Definitions and structural lemmas for Skew Tangent Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewTangentReduction.lean

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
namespace GlobalTheory.SUCongRed
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
end GlobalTheory.SUCongRed


