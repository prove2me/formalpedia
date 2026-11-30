-- Prove2me | Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardKilledByIdealModIntEqAbsNormPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardKilledByIdealModIntEqAbsNormPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:46.554156+00:00
-- url     : https://prove2.me/theorems/139fe84b-679f-4d95-ada2-173405994afa
-- title:
--   Card Killed By Ideal Mod Int Eq Abs Norm Pow
-- statement:
--   Definitions and structural lemmas for Card Killed By Ideal Mod Int Eq Abs Norm Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardKilledByIdealModIntEqAbsNormPow.lean

import Mathlib
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardQuotPowSmulBoundsDvrFgModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NumberField
namespace GlobalTheory.TorsQuotCount
variable {K : Type} [Field K] [NumberField K] {M : Type} [AddCommGroup M] [Module (𝓞 K) M]
end GlobalTheory.TorsQuotCount


