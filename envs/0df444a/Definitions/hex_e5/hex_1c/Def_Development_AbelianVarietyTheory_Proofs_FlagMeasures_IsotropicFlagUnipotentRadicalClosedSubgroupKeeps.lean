-- Prove2me | Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:31:42.842388+00:00
-- url     : https://prove2.me/theorems/e51c8551-ec09-4ff9-9d16-bfe46a80accb
-- title:
--   Isotropic Flag Unipotent Radical Closed Subgroup Keeps
-- statement:
--   Definitions and structural lemmas for Isotropic Flag Unipotent Radical Closed Subgroup Keeps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnipotentRadicalClosedSubgroupKeeps.lean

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
namespace GlobalTheory.FlagMeas.UnipRad
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.FlagMeas.UnipRad


