-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.coeff_prod_mem_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:16:11.056136+00:00
-- url     : https://prove2.me/submissions/d1a79321-71aa-421e-a619-c6b34c6eb236

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_59.hex_4b.Thm_GlobalTheory_PDA_PDPoly_coeff_expTerm
import Theorems.hex_92.hex_14.Thm_GlobalTheory_PDA_PDPoly_e_succ_mem_aug
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) (c : ℕ →₀ B) (n : ℕ) (hn : n ≠ 0) :
    coeff n (c.prod Q.expTerm) ∈ Q.aug := by
  revert n
  refine Finset.prod_induction _ (fun f : PowerSeries Q.P ↦ ∀ n, n ≠ 0 → coeff n f ∈ Q.aug) ?_ ?_ ?_
  · intro f g hf hg n hn
    rw [coeff_mul]
    refine Ideal.sum_mem _ fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases eq_or_ne x.1 0 with h0 | h0
    · exact Ideal.mul_mem_left _ _ (hg _ (by omega))
    · exact Ideal.mul_mem_right _ _ (hf _ h0)
  · intro n hn; simp [coeff_one, hn]
  · intro k _ n hn
    rcases eq_or_ne k 0 with rfl | hk
    · simp [PDPoly.expTerm, coeff_one, hn]
    · rw [Q.coeff_expTerm hk]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero hn hk)
      rw [hj]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Q.e_succ_mem_aug j))
end PDPoly
end GlobalTheory.PDA
