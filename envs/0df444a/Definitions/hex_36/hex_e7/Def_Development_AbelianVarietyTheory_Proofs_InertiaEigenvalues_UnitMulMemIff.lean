-- Prove2me | Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T13:07:37.906477+00:00
-- url     : https://prove2.me/theorems/36e74d8e-c852-451c-a4c1-f1701ecb8d5b
-- title:
--   Unit Mul Mem Iff
-- statement:
--   Definitions and structural lemmas for Unit Mul Mem Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
namespace GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
end GlobalTheory.HermNbr


