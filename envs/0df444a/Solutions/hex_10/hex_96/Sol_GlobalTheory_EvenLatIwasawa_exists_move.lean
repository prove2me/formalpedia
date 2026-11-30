-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:50.841881+00:00
-- url     : https://prove2.me/submissions/21edbdf4-41eb-4c99-a0dc-29a863c82ff9

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Theorems.hex_9b.hex_3d.Thm_GlobalTheory_EvenLatIwasawa_hform_add_right
import Theorems.hex_10.hex_30.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_right
import Theorems.hex_ee.hex_81.Thm_GlobalTheory_EvenLatIwasawa_hform_add_left
import Theorems.hex_d0.hex_f8.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_left
import Theorems.hex_ca.hex_a6.Thm_GlobalTheory_EvenLatIwasawa_hform_swap
import Theorems.hex_e8.hex_31.Thm_P2M_GlobalTheory_EvenLatIwasawa_smul_mem__24ae9caf18c8
import Theorems.hex_c4.hex_52.Thm_GlobalTheory_EvenLatIwasawa_exists_reflection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
variable {R : Subring A} {L : Submodule R (Fin n → A)}
namespace GlobalTheory.EvenLatIwasawa
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hJ : ∀ i j, σ (J j i) = J i j) (hR : ∀ a ∈ R, σ a ∈ R)
    (hL : ∀ u ∈ L, ∀ v ∈ L, hform σ J u v ∈ R) {x z : Fin n → A} (hx : x ∈ L) (hz : z ∈ L)
    (hxx : hform σ J x x = 0) (hzz : hform σ J z z = 0) {η d : A} (hη : η ∈ R) (hd : d ∈ R) (hηη : η * η = η)
    (hση : σ η = η) (h : η * hform σ J z x * d = η) :
    ∃ k ∈ UJ σ J ⊓ stabGL L, k.1 *ᵥ x = (1 - η) • x + η • z := by
  have h2 : η * hform σ J x z * σ d = η := by
    have := congrArg σ h
    rwa [map_mul, map_mul, hση, ← hform_swap hσ hJ] at this
  have hu : x + (-1 : A) • z ∈ L := add_mem hx (smul_mem' (neg_mem (one_mem _)) hz)
  obtain ⟨k, hk, hkv⟩ := exists_reflection hσ hJ hR hL hu (mul_mem hη hd) (by
    simp only [hform_add_left, hform_add_right, hform_smul_left, hform_smul_right, map_mul, hση, hxx, hzz, map_neg, map_one]
    linear_combination (-η * σ d) * h + (-η * d) * h2 + (- d - σ d) * hηη)
  refine ⟨k, hk, ?_⟩
  rw [hkv]
  simp only [hform_add_left, hform_smul_left, hxx, map_neg, map_one]
  have : η * d * (0 + -1 * hform σ J z x) = -η := by linear_combination -h
  rw [this]
  module
end GlobalTheory.EvenLatIwasawa
