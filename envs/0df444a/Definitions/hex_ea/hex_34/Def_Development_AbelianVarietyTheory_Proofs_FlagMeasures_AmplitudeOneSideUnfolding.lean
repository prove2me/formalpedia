-- Prove2me | Definitions.hex_ea.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideUnfolding
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideUnfolding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:49:25.585454+00:00
-- url     : https://prove2.me/theorems/ea34d83f-9782-4e2e-87a3-da25e3d0f09b
-- title:
--   Amplitude One Side Unfolding
-- statement:
--   Definitions and structural lemmas for Amplitude One Side Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeOneSideUnfolding.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.OnePiece
variable {k r : ℕ}
def grp (k r : ℕ) : Set (Mt k r) := {x | Matrix.of x ∈ GG k r}
end GlobalTheory.Amp.OnePiece


