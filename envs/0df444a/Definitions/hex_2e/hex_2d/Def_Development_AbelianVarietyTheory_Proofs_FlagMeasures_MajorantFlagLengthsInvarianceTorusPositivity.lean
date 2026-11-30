-- Prove2me | Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T23:08:24.358735+00:00
-- url     : https://prove2.me/theorems/2e2de206-796e-5191-a7da-d6c451be3f08
-- title:
--   Majorant Flag Lengths Invariance Torus Positivity
-- statement:
--   Definitions and structural lemmas for Majorant Flag Lengths Invariance Torus Positivity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantFlagLengthsInvarianceTorusPositivity.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.Amp.LInv
open GlobalTheory.Mom.LowVec
variable {k r : ℕ}
end GlobalTheory.Amp.LInv


