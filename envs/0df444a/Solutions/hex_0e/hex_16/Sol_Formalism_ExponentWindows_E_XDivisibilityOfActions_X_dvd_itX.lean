-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.X_dvd_itX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:09:08.288436+00:00
-- url     : https://prove2.me/submissions/1c500af6-8dfd-41ec-99af-63a7e5542ae1

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_a1.hex_bd.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd__X_06beb341b66d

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
open Formalism.ExponentWindows.E.XDivisibilityOfActions
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (B : Base O) (h : B.E3) (k : ℕ) : X ∣ (⇑B.φ)^[k] X := by
  induction k with
  | zero => exact dvd_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (X_dvd_φX B h).trans (map_dvd B.φ ih)
end Formalism.ExponentWindows.E.XDivisibilityOfActions
