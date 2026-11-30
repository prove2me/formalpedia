-- Prove2me | Definitions.hex_21.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecial
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecial
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T22:13:51.666145+00:00
-- url     : https://prove2.me/theorems/219056dd-9f57-558a-83cc-974d765afdea
-- title:
--   Smooth On Group Of Special
-- statement:
--   Definitions and structural lemmas for Smooth On Group Of Special, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothOnGroupOfSpecial.lean

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.SmoothCentral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
end GlobalTheory.SmoothCentral


