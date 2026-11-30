-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Sq.char_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:25.050487+00:00
-- url     : https://prove2.me/submissions/a7636fcd-a445-4f50-81c5-4ed6894835a9

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Eq.Sq
theorem _root_.solution {G K : AddSubgroup V} {R : Finset V} (hRG : ∀ x ∈ R, x ∈ G)
    (hu : ∀ x ∈ R, ∀ y ∈ R, x - y ∈ K → x = y) (hc : ∀ y ∈ G, ∃ x ∈ R, y - x ∈ K)
    (χ : V → ℂ) (hmul : ∀ x y, χ (x + y) = χ x * χ y) (hK : ∀ k ∈ K, χ k = 1) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ x ∈ R, χ x = r := by
  by_cases h : ∀ x ∈ R, χ x = 1
  · refine ⟨R.card, by positivity, ?_⟩
    rw [Finset.sum_congr rfl h]; simp
  · push Not at h
    obtain ⟨g, hg, hg1⟩ := h
    refine ⟨0, le_refl _, ?_⟩
    have hσ : ∀ x ∈ R, ∃ y ∈ R, (g + x) - y ∈ K := fun x hx => hc _ (G.add_mem (hRG g hg) (hRG x hx))
    choose! σ hσR hσK using hσ
    have hinj : ∀ x ∈ R, ∀ y ∈ R, σ x = σ y → x = y := by
      intro x hx y hy hxy
      apply hu x hx y hy
      have := K.sub_mem (hσK x hx) (hσK y hy)
      rw [hxy] at this
      have e : g + x - σ y - (g + y - σ y) = x - y := by abel
      rw [e] at this; exact this
    have himg : R.image σ = R := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hσR x hx
      · rw [Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)]
    have hsum : χ g * ∑ x ∈ R, χ x = ∑ x ∈ R, χ x := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ R, χ g * χ x = ∑ x ∈ R, χ (σ x) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [← hmul]
            have e : g + x = σ x + (g + x - σ x) := by abel
            rw [e, hmul, hK _ (hσK x hx), mul_one]
        _ = ∑ x ∈ R.image σ, χ x := (Finset.sum_image (fun x hx y hy h => hinj x hx y hy h)).symm
        _ = ∑ x ∈ R, χ x := by rw [himg]
    have h0 : (χ g - 1) * ∑ x ∈ R, χ x = 0 := by rw [sub_mul, hsum, one_mul, sub_self]
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd (sub_eq_zero.1 h0) hg1
    · simpa using h0
end Formalism.L2.PairingIndexBounds.Eq.Sq
