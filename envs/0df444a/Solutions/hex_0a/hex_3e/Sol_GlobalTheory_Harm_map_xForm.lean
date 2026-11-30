-- Prove2me | solution 1 for GlobalTheory.Harm.map_xForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:52.947832+00:00
-- url     : https://prove2.me/submissions/5013a90c-b30a-4fa5-8623-08a9e10863cf

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_2e.hex_e7.Thm_GlobalTheory_Harm_map_rowForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (f : R →+* S) (t : T) (a : Fin p) (ε : κ → R) :
    MvPolynomial.map f (xForm t a ε : Poly R T p q κ) = xForm t a (f ∘ ε) := map_rowForm _ _ _ _
end GlobalTheory.Harm
