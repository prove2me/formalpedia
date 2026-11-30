-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.char_eq_of_thetaChar_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:43:19.380033+00:00
-- url     : https://prove2.me/submissions/10dc01df-0c0e-4f15-bbda-87e085a39be1

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Theorems.hex_bd.hex_ef.Thm_GlobalTheory_ThetaCompare_exists_eq_half
import Theorems.hex_e5.hex_ae.Thm_GlobalTheory_CanTh_thetaChar_eq_theta
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e8.hex_5d.Thm_GlobalTheory_entire_eq_zero_of_mul_continuous_eq_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_8c.hex_10.Thm_GlobalTheory_two_dvd_of_entire_sign_periodic
import Theorems.hex_d3.hex_e7.Thm_ReciprocityTheory_PTheta_eC_add
import Theorems.hex_67.hex_f4.Thm_ReciprocityTheory_PTheta_thetaQuasiPeriod_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.ThetaCompare
variable {g : ℕ}
namespace GlobalTheory.ThetaCompare
theorem _root_.solution {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ SiegelH (Fin g))
    {a b a' b' : Fin g → ℂ} (ha : ∀ k, a k = 0 ∨ a k = 1 / 2) (hb : ∀ k, b k = 0 ∨ b k = 1 / 2)
    (ha' : ∀ k, a' k = 0 ∨ a' k = 1 / 2) (hb' : ∀ k, b' k = 0 ∨ b' k = 1 / 2)
    {ρ : (Fin g → ℂ) → ℂ} (hρ : Differentiable ℂ ρ) (hρ0 : ρ 0 ≠ 0)
    (h : ∀ z, thetaChar τ a b z = ρ z * thetaChar τ a' b' z) : a' = a ∧ b' = b := by
  obtain ⟨p, hp, rfl⟩ := exists_eq_half ha
  obtain ⟨q, hq, rfl⟩ := exists_eq_half hb
  obtain ⟨p', hp', rfl⟩ := exists_eq_half ha'
  obtain ⟨q', hq', rfl⟩ := exists_eq_half hb'
  simp only [CanTh.thetaChar_eq_theta] at h
  have key := two_dvd_of_entire_sign_periodic hτ hρ hρ0
    (N := fun n m => p ⬝ᵥ m - p' ⬝ᵥ m - (q ⬝ᵥ n - q' ⬝ᵥ n)) (fun n m z => by
      rw [← sub_eq_zero]
      refine entire_eq_zero_of_mul_continuous_eq_zero
        (f := fun z => ρ (z + τ *ᵥ ofIntVec n + ofIntVec m) - _ * ρ z)
        ((hρ.comp ((differentiable_id.add_const _).add_const _)).sub (hρ.const_mul _))
        (differentiable_theta hτ (fun k => (p' k : ℝ) / 2) (fun k => (q' k : ℝ) / 2)).continuous
        (theta_ne_zero hτ _ _) (fun z => ?_) z
      have h1 := h (z + τ *ᵥ ofIntVec n + ofIntVec m)
      rw [thetaQuasiPeriod_holds _ _ _ _ _ n m hτ.1, thetaQuasiPeriod_holds _ _ _ _ _ n m hτ.1, h] at h1
      have h2 : autFactor (fun k => (p k : ℝ) / 2) (fun k => (q k : ℝ) / 2) τ n m z =
          eC (((p ⬝ᵥ m - p' ⬝ᵥ m - (q ⬝ᵥ n - q' ⬝ᵥ n) : ℤ) : ℂ) / 2) *
            autFactor (fun k => (p' k : ℝ) / 2) (fun k => (q' k : ℝ) / 2) τ n m z := by
        have e : ∀ r s : Fin g → ℤ, ofRealVec (fun k => (r k : ℝ) / 2) ⬝ᵥ ofIntVec s = ((r ⬝ᵥ s : ℤ) : ℂ) / 2 :=
          fun r s => by
            simp only [dotProduct, ofRealVec, ofIntVec]
            push_cast
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by ring
        rw [autFactor, autFactor, ← mul_assoc, e, e, e, e]
        congr 1
        rw [← eC_add]
        congr 1
        push_cast
        ring
      rw [h2] at h1
      refine mul_left_cancel₀ (a := autFactor (fun k => (p' k : ℝ) / 2) (fun k => (q' k : ℝ) / 2) τ n m z)
        (mul_ne_zero (eC_ne_zero _) (eC_ne_zero _)) ?_
      linear_combination -h1)
  have e1 : p' = p := funext fun k => by
    have := key 0 (Pi.single k 1)
    simp only [dotProduct_single, dotProduct_zero, mul_one] at this
    have := hp k
    have := hp' k
    omega
  have e2 : q' = q := funext fun k => by
    have := key (Pi.single k 1) 0
    simp only [dotProduct_single, dotProduct_zero, mul_one] at this
    have := hq k
    have := hq' k
    omega
  rw [e1, e2]
  exact ⟨rfl, rfl⟩
end GlobalTheory.ThetaCompare
