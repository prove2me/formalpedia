-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.fixed_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:42.45855+00:00
-- url     : https://prove2.me/submissions/0806fc1d-59cb-47ff-a1cc-a7ebbf55f9cb

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_5a.hex_03.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_fixed_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (Lev : Level LL Ks Δ) (ℓ s : ℕ) (h1 : Lev.FiniteOrderFixed ℓ s) {W : Type} [AddCommGroup W]
    [Module LL W] (y : Ks ⊗[LL] W) (hσ : tD W Lev.σ y = y) (hτ : ∀ j, tD W (Lev.τ j) y = y) :
    ∃ w : W, y = (1 : Ks) ⊗ₜ[LL] w := fixed_const (insert Lev.σ (Set.range Lev.τ))
    (fun x hx => h1.2 x (hx _ (Set.mem_insert _ _))
      (fun j => hx _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩))) y
    (fun τ' hτ' => by
      rcases hτ' with rfl | ⟨j, rfl⟩
      · exact hσ
      · exact hτ j)
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
