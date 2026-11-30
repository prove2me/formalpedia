-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.bij_Lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:53:28.254305+00:00
-- url     : https://prove2.me/submissions/772dc51b-c7fa-461a-9481-2c8faaf15be2

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_9e.hex_8e.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_bij_mul
import Theorems.hex_09.hex_e9.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_bij_pow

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
theorem _root_.solution (H : ℕ → ℕ) (ell : ℕ) (h : ∀ s < ell, L.Inv (B.p s)) :
    Function.Bijective fun v : V => Formalism.ExponentWindows.abelian₂ B.p H ell • v := by
  simp only [Formalism.ExponentWindows.abelian₂]
  induction ell with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, one_smul]; exact Function.bijective_id
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact bij_mul (ih fun s hs => h s (by omega)) (bij_pow (h k (by omega)) _)
end Formalism.ExponentWindows.E.XDivisibilityOfActions
