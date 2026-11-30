-- Prove2me | solution 1 for GlobalTheory.Harm.colSubst_minorProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:12:59.812092+00:00
-- url     : https://prove2.me/submissions/a8420046-8583-4cf9-ac36-acdd2f8ef9eb

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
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
variable [Fintype κ] [Fintype κ'] [Fintype κ'']
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    colSubst A B (minorProd c c' ε φ) =
      minorProd c c' (fun t a => ε t a ᵥ* A t) (fun t b => B t *ᵥ φ t b) := by
  simp only [minorProd, map_prod, map_mul, map_pow]
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  · exact Finset.prod_congr rfl fun i _ => congrArg (· ^ c t i)
      (ringHom_xMinor (colSubst A B).toRingHom t i (ε t) (fun a => ε t a ᵥ* A t)
        fun a b => colSubst_xForm _ _ _ _ _)
  · exact Finset.prod_congr rfl fun i _ => congrArg (· ^ c' t i)
      (ringHom_yMinor (colSubst A B).toRingHom t i (φ t) (fun a => B t *ᵥ φ t a)
        fun a b => colSubst_yForm _ _ _ _ _)
end GlobalTheory.Harm
