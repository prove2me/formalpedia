-- Prove2me | solution 1 for GlobalTheory.HermEichler.eich_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:14.522005+00:00
-- url     : https://prove2.me/submissions/97c20fd3-05ec-4058-ab34-d2576668a623

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
import Theorems.hex_af.hex_e4.Thm_GlobalTheory_HermEichler_hf_neg_left
import Theorems.hex_a7.hex_64.Thm_GlobalTheory_HermEichler_hf_neg_right
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_HermEichler_eich_mul
import Theorems.hex_7c.hex_4c.Thm_GlobalTheory_HermEichler_eich_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] {c : R →+* R} {n m : ℕ} {J : Matrix (Fin n) (Fin n) R}
namespace GlobalTheory.HermEichler
theorem _root_.solution (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) {x : Fin n → R}
    {ι : Matrix (Fin n) (Fin m) R} (hxx : hf c J x x = 0) (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) (a : R) (v : Fin m → R) :
    eich c J x ι a v * eich c J x ι (-a - hf c J (ι *ᵥ v) (ι *ᵥ v)) (-v) = 1 ∧
      eich c J x ι (-a - hf c J (ι *ᵥ v) (ι *ᵥ v)) (-v) * eich c J x ι a v = 1 := by
  rw [eich_mul hc hJ hxx hιx, eich_mul hc hJ hxx hιx]
  constructor
  · convert eich_zero (c := c) (J := J) x ι using 2
    · simp [Matrix.mulVec_neg, hf_neg_left] <;> ring
    · simp
  · convert eich_zero (c := c) (J := J) x ι using 2
    · simp [Matrix.mulVec_neg, hf_neg_right] <;> ring
    · simp
end GlobalTheory.HermEichler
