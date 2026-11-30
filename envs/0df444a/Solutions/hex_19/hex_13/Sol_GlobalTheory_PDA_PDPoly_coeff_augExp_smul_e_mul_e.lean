-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.coeff_augExp_smul_e_mul_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:27:50.705536+00:00
-- url     : https://prove2.me/submissions/02383e91-857e-4345-ac8a-fc0b7be55af7

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_f4.hex_6f.Thm_GlobalTheory_PDA_choose_pow_mul_uniformBell
import Theorems.hex_59.hex_4b.Thm_GlobalTheory_PDA_PDPoly_coeff_expTerm
import Theorems.hex_f2.hex_64.Thm_GlobalTheory_PDA_PDPoly_augExp_smul_e
import Theorems.hex_63.hex_66.Thm_GlobalTheory_PDA_PDPoly_e_pow
import Theorems.hex_b4.hex_81.Thm_GlobalTheory_PDA_PDPoly_augExp_e
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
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
theorem _root_.solution (Q : PDPoly B) (b : B) (m : ℕ) {K : ℕ} (hK : K ≠ 0) (n : ℕ) :
    coeff n (Q.augExp ((b • Q.e m) * Q.e K)) = (b • Q.e m) ^ n * coeff n (Q.augExp (Q.e K)) := by
  rw [smul_mul_assoc, Q.e_mul, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul B, smul_smul, Q.augExp_smul_e,
    Q.coeff_expTerm (by omega), Q.augExp_e, Q.coeff_expTerm hK, smul_pow, Algebra.smul_def, map_pow, map_one,
    one_pow, one_mul, map_mul, map_natCast]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Q.e_zero]
  · rw [Q.e_pow hm, show n * (m + K) = n * m + n * K from mul_add _ _ _]
    have h := choose_pow_mul_uniformBell m K n hm hK
    calc (algebraMap B Q.P b * ((m + K).choose m : Q.P)) ^ n * ((n.uniformBell (m + K) : Q.P) * Q.e (n * m + n * K))
        = algebraMap B Q.P b ^ n * (((m + K).choose m ^ n * n.uniformBell (m + K) : ℕ) : Q.P) *
            Q.e (n * m + n * K) := by push_cast; ring
      _ = algebraMap B Q.P b ^ n * ((n.factorial * n.uniformBell m * n.uniformBell K : ℕ) : Q.P) *
            (((n * m + n * K).choose (n * m) : Q.P) * Q.e (n * m + n * K)) := by rw [h]; push_cast; ring
      _ = _ := by rw [← Q.e_mul]; push_cast; ring
end PDPoly
end GlobalTheory.PDA
