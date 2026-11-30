-- Prove2me | Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdPowMemOfLe
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdPowMemOfLe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:15:05.918065+00:00
-- url     : https://prove2.me/theorems/ff734876-f42c-52d4-bde9-6604f7b92ee9
-- title:
--   Std Pow Mem Of Le
-- statement:
--   Definitions and structural lemmas for Std Pow Mem Of Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdPowMemOfLe.lean

import Mathlib
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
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


