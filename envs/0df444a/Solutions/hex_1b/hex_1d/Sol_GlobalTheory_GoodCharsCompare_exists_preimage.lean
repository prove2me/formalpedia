-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.exists_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:26:40.180332+00:00
-- url     : https://prove2.me/submissions/8252be63-6710-4279-b556-00a43f133f1c

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Theorems.hex_a1.hex_df.Thm_GlobalTheory_GoodCharsCompare_g_pow_sub_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
open Polynomial
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
namespace _root_.GlobalTheory.GoodCharsCompare
theorem _root_.solution {ω : _root_.Formalism.CyclotomicNorms.Fbar g →*₀ ℂ}
    (hω : Function.Injective ω) {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ^ (g ^ d - 1) = 1) :
    ∃ y : _root_.Formalism.CyclotomicNorms.Fbar g, y ^ (g ^ d - 1) = 1 ∧ ω y = z := by
  classical
  have hg : g.Prime := Fact.out
  have npos := _root_.GlobalTheory.GoodCharsCompare.g_pow_sub_pos (g := g) hd
  have hnF : ((g ^ d - 1 : ℕ) : _root_.Formalism.CyclotomicNorms.Fbar g) ≠ 0 := by
    rw [Nat.cast_sub (Nat.one_le_pow d g hg.pos), Nat.cast_pow, CharP.cast_eq_zero,
      zero_pow hd.ne', zero_sub, Nat.cast_one, neg_ne_zero]
    exact one_ne_zero
  have hsep : (X ^ (g ^ d - 1) - C (1 : _root_.Formalism.CyclotomicNorms.Fbar g)).Separable :=
    separable_X_pow_sub_C 1 hnF one_ne_zero
  have hA : (nthRoots (g ^ d - 1) (1 : _root_.Formalism.CyclotomicNorms.Fbar g)).toFinset.card = g ^ d - 1 := by
    unfold nthRoots
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      natDegree_X_pow_sub_C]
  have himage : (nthRoots (g ^ d - 1) (1 : _root_.Formalism.CyclotomicNorms.Fbar g)).toFinset.image ω ⊆
      (nthRoots (g ^ d - 1) (1 : ℂ)).toFinset := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, mem_nthRoots npos] at hy ⊢
    rw [← map_pow, hy, map_one]
  have hcardB : (nthRoots (g ^ d - 1) (1 : ℂ)).toFinset.card ≤ g ^ d - 1 :=
    (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have heq := Finset.eq_of_subset_of_card_le himage
    (by rw [Finset.card_image_of_injective _ hω, hA]; exact hcardB)
  have hzB : z ∈ (nthRoots (g ^ d - 1) (1 : ℂ)).toFinset := by
    rw [Multiset.mem_toFinset, mem_nthRoots npos]
    exact hz
  rw [← heq] at hzB
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzB
  rw [Multiset.mem_toFinset, mem_nthRoots npos] at hy
  exact ⟨y, hy, rfl⟩
end _root_.GlobalTheory.GoodCharsCompare
end GlobalTheory.GoodCharsCompare
