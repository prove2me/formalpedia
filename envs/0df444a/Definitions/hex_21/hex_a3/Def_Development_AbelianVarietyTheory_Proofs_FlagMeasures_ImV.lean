-- Prove2me | Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:04:37.916995+00:00
-- url     : https://prove2.me/theorems/21a31d5a-d7a3-465e-86e7-b28db7f3c5a2
-- title:
--   Im V
-- statement:
--   Definitions and structural lemmas for Im V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ImV.lean

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace GlobalTheory.SnMass.SkewVol
variable {E : Type} [Field E] [NumberField E]
def reV (x : E) : InfinitePlace E → ℝ := fun w => (w.embedding x).re
def imV (x : E) : InfinitePlace E → ℝ := fun w => (w.embedding x).im
end GlobalTheory.SnMass.SkewVol


