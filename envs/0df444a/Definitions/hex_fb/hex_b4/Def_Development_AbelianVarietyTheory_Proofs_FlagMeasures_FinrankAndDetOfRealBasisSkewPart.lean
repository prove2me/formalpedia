-- Prove2me | Definitions.hex_fb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankAndDetOfRealBasisSkewPart
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankAndDetOfRealBasisSkewPart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:15:10.166754+00:00
-- url     : https://prove2.me/theorems/fbb4b8d7-891d-552e-ae21-46dc96372d1b
-- title:
--   Finrank And Det Of Real Basis Skew Part
-- statement:
--   Definitions and structural lemmas for Finrank And Det Of Real Basis Skew Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinrankAndDetOfRealBasisSkewPart.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.RealFormBasis
variable {n : ℕ} (ε : Fin n → Bool)
end GlobalTheory.RealFormBasis


