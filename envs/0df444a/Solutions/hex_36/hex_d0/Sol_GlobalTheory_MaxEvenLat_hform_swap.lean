-- Prove2me | solution 1 for GlobalTheory.MaxEvenLat.hform_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:49.320163+00:00
-- url     : https://prove2.me/submissions/3c045c35-afde-4dd5-af5c-5a6d4cd5fd40

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.MaxEvenLat
open Formalism.UG
variable {A : Type} [CommRing A] {n : ℕ}
namespace GlobalTheory.MaxEvenLat
theorem _root_.solution (σ : A →+* A) (hσ : ∀ a, σ (σ a) = a) (J : Matrix (Fin n) (Fin n) A)
    (hJ : ∀ i j, σ (J j i) = J i j) (x y : Fin n → A) :
    hform σ J y x = σ (hform σ J x y) := by
  simp only [hform, map_sum, map_mul, hσ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hJ]
  ring
end GlobalTheory.MaxEvenLat
