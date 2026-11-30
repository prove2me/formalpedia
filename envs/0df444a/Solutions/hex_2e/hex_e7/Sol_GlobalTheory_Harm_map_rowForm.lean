-- Prove2me | solution 1 for GlobalTheory.Harm.map_rowForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:33:36.071518+00:00
-- url     : https://prove2.me/submissions/5e96791f-6c26-4af7-b2e6-1bceab33c6c6

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan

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
theorem _root_.solution (f : R →+* S) (t : T) (r : Fin p ⊕ Fin q) (v : κ → R) :
    MvPolynomial.map f (rowForm t r v) = rowForm t r (f ∘ v) := by
  simp [rowForm_apply]
end GlobalTheory.Harm
