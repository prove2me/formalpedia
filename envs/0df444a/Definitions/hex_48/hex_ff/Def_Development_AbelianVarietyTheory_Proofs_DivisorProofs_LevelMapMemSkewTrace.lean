-- Prove2me | Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTrace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTrace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:39.887813+00:00
-- url     : https://prove2.me/theorems/48ff681f-bed7-5d91-b8ae-7b0ecd998d94
-- title:
--   Level Map Mem Skew Trace
-- statement:
--   Definitions and structural lemmas for Level Map Mem Skew Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapMemSkewTrace.lean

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
namespace GlobalTheory.SUCong.LevMem
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
end GlobalTheory.SUCong.LevMem


