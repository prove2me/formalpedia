-- Prove2me | Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:57:14.257671+00:00
-- url     : https://prove2.me/theorems/7203fd10-07d0-4c9e-9b45-155530750909
-- title:
--   Perp Eq Perp Nb
-- statement:
--   Definitions and structural lemmas for Perp Eq Perp Nb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PerpEqPerpNb.lean

import Mathlib
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfNotDvd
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


