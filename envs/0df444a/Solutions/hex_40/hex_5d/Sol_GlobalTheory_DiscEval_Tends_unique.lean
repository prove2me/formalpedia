-- Prove2me | solution 1 for GlobalTheory.DiscEval.Tends.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:04:31.761084+00:00
-- url     : https://prove2.me/submissions/14a17902-2106-4c6a-8a5c-3336f7e2adb5

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Theorems.hex_8d.hex_9e.Thm_GlobalTheory_DiscEval_eq_zero_of_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}
namespace GlobalTheory.DiscEval
namespace Tends
theorem _root_.solution [IsHausdorff (Ideal.span {(p : C)}) C] (hi : Function.Injective i) {s : ℕ → B} {y y' : B}
    (h : Tends p i s y) (h' : Tends p i s y') : y = y' := by
  have key : ∀ r : ℕ, ∃ z : C, y - y' = i ((p : C) ^ r * z) := fun r => by
    obtain ⟨N, hN⟩ := h r
    obtain ⟨N', hN'⟩ := h' r
    obtain ⟨z, hz⟩ := hN (max N N') (le_max_left _ _)
    obtain ⟨z', hz'⟩ := hN' (max N N') (le_max_right _ _)
    exact ⟨z' - z, by rw [mul_sub, map_sub, ← hz, ← hz']; ring⟩
  obtain ⟨z, hz⟩ := key 0
  rw [pow_zero, one_mul] at hz
  have : z = 0 := eq_zero_of_dvd (p := p) fun r => (key r).imp fun w hw => hi (hz.symm.trans hw)
  rwa [this, map_zero, sub_eq_zero] at hz
end Tends
end GlobalTheory.DiscEval
