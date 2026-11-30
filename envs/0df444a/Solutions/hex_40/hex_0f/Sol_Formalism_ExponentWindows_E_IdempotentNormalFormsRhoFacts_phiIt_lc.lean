-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.phiIt_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:23:37.964616+00:00
-- url     : https://prove2.me/submissions/f1b6bb1c-79ac-40a1-972d-42ebe26d11c5

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_58.hex_09.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_lc_pow
import Theorems.hex_03.hex_9f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution (i : ZMod n) (k K : ℕ) (v : V) :
    L.phiIt i k (B.lc ^ K • v) = B.lc ^ K • L.phiIt i k v := by
  rw [lc_pow, phiIt_C]
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
