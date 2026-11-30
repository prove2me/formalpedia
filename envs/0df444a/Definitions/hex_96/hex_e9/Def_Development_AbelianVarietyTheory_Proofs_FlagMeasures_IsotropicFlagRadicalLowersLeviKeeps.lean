-- Prove2me | Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagRadicalLowersLeviKeeps
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagRadicalLowersLeviKeeps
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:55:38.510806+00:00
-- url     : https://prove2.me/theorems/96e9e0f9-7534-5553-a70a-ad2d93a88387
-- title:
--   Isotropic Flag Radical Lowers Levi Keeps
-- statement:
--   Definitions and structural lemmas for Isotropic Flag Radical Lowers Levi Keeps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagRadicalLowersLeviKeeps.lean

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
namespace GlobalTheory.IwConst.FlagMem
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.IwConst.FlagMem


