-- Prove2me | Definitions.hex_8b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOnRightDerivativeFamilyModerateGrowth
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOnRightDerivativeFamilyModerateGrowth
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:28:06.252927+00:00
-- url     : https://prove2.me/theorems/8b9718a4-6b85-5f4c-87ef-c67d7b0e1452
-- title:
--   Continuous On Right Derivative Family Moderate Growth
-- statement:
--   Definitions and structural lemmas for Continuous On Right Derivative Family Moderate Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOnRightDerivativeFamilyModerateGrowth.lean

import Mathlib
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotMemOfMulExp
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped Topology
namespace GlobalTheory.TypeSum.DerFamCont
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.TypeSum.DerFamCont
end


