-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.bij_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:38.139052+00:00
-- url     : https://prove2.me/submissions/803200a3-f583-4b05-99bd-33a986b70246

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_9e.hex_8e.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_bij_mul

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution {a : PowerSeries O} (ha : Function.Bijective fun v : V => a • v) (k : ℕ) :
    Function.Bijective fun v : V => a ^ k • v := by
  induction k with
  | zero => simp only [pow_zero, one_smul]; exact Function.bijective_id
  | succ k ih => rw [pow_succ]; exact bij_mul ih ha
end Formalism.ExponentWindows.E.XDivisibilityOfActions
