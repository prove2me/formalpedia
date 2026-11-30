-- Prove2me | Definitions.hex_46.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactIntegralUnitaryPointsAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactIntegralUnitaryPointsAtPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:05:11.545196+00:00
-- url     : https://prove2.me/theorems/467d9249-1148-5381-bb08-2701e1befd3f
-- title:
--   Is Compact Integral Unitary Points At Place
-- statement:
--   Definitions and structural lemmas for Is Compact Integral Unitary Points At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactIntegralUnitaryPointsAtPlace.lean

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain GlobalTheory.LKTrip
open scoped TensorProduct
namespace GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OrbFinAf


