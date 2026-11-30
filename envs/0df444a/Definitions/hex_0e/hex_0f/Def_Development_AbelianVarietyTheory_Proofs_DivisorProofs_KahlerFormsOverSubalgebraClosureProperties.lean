-- Prove2me | Definitions.hex_0e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosureProperties
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosureProperties
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:46:38.971908+00:00
-- url     : https://prove2.me/theorems/0e0fbc6b-5708-5cf4-aae0-5d04810fae4a
-- title:
--   Kahler Forms Over Subalgebra Closure Properties
-- statement:
--   Definitions and structural lemmas for Kahler Forms Over Subalgebra Closure Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraClosureProperties.lean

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
noncomputable section
namespace GlobalTheory.PD
variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable {k K}
end GlobalTheory.PD


