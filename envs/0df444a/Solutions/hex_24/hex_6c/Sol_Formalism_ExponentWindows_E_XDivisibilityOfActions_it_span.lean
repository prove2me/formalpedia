-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.it_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:51:26.06374+00:00
-- url     : https://prove2.me/submissions/9360c648-dd7c-425c-8848-fa373918db5f

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_38.hex_c4.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_dvd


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
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (f : PowerSeries O →ₐ[O] PowerSeries O) (k : ℕ) {a b : PowerSeries O}
    (h : a ∈ Ideal.span {b}) : (⇑f)^[k] a ∈ Ideal.span {(⇑f)^[k] b} := by
  rw [Ideal.mem_span_singleton] at h ⊢
  exact it_dvd f k h
end Formalism.ExponentWindows.E.XDivisibilityOfActions
