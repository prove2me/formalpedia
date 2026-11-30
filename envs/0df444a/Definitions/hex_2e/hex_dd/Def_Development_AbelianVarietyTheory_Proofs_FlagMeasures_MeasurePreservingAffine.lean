-- Prove2me | Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingAffine
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingAffine
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:45:35.975756+00:00
-- url     : https://prove2.me/theorems/2edd7590-b758-4679-b19e-d29eb7dcc197
-- title:
--   Measure Preserving Affine
-- statement:
--   Definitions and structural lemmas for Measure Preserving Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingAffine.lean

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped Classical
namespace GlobalTheory.LoopVol
variable {N : ℕ}
end GlobalTheory.LoopVol
end


