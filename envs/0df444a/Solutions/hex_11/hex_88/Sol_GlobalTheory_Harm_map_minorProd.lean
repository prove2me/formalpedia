-- Prove2me | solution 1 for GlobalTheory.Harm.map_minorProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:30:21.349428+00:00
-- url     : https://prove2.me/submissions/eb1a3de7-c524-411d-869b-ad658cf85670

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_0a.hex_3e.Thm_GlobalTheory_Harm_map_xForm
import Theorems.hex_a7.hex_ba.Thm_GlobalTheory_Harm_map_yForm
import Theorems.hex_e4.hex_2f.Thm_GlobalTheory_Harm_ringHom_xMinor
import Theorems.hex_71.hex_86.Thm_GlobalTheory_Harm_ringHom_yMinor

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
theorem _root_.solution [Fintype T] (f : R →+* S) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    MvPolynomial.map f (minorProd c c' ε φ) =
      minorProd c c' (fun t a => f ∘ ε t a) (fun t b => f ∘ φ t b) := by
  simp only [minorProd, map_prod, map_mul, map_pow]
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by
      rw [ringHom_xMinor _ t i (ε t) (fun a => f ∘ ε t a) fun a b => map_xForm _ _ _ _]
  · exact Finset.prod_congr rfl fun i _ => by
      rw [ringHom_yMinor _ t i (φ t) (fun a => f ∘ φ t a) fun a b => map_yForm _ _ _ _]
end GlobalTheory.Harm
