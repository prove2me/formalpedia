-- Prove2me | Definitions.hex_e9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaNearOneCompactNearLeviIntersection
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaNearOneCompactNearLeviIntersection
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T01:54:40.611449+00:00
-- url     : https://prove2.me/theorems/e9b96333-2c02-5492-828d-641a4b396b0e
-- title:
--   Iwasawa Near One Compact Near Levi Intersection
-- statement:
--   Definitions and structural lemmas for Iwasawa Near One Compact Near Levi Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaNearOneCompactNearLeviIntersection.lean

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
namespace GlobalTheory.IwConst.CloseLevi
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.IwConst.CloseLevi


