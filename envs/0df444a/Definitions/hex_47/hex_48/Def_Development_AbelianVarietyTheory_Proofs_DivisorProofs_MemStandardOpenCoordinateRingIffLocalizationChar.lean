-- Prove2me | Definitions.hex_47.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStandardOpenCoordinateRingIffLocalizationChar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStandardOpenCoordinateRingIffLocalizationChar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:46:45.285356+00:00
-- url     : https://prove2.me/theorems/4748b80a-38c5-5477-bf91-e423b19d16ea
-- title:
--   Mem Standard Open Coordinate Ring Iff Localization Char
-- statement:
--   Definitions and structural lemmas for Mem Standard Open Coordinate Ring Iff Localization Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemStandardOpenCoordinateRingIffLocalizationChar.lean

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
namespace GlobalTheory.PD.Loc
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} {x : Fin (d + 1) → F}
end GlobalTheory.PD.Loc


