-- Prove2me | solution 1 for GlobalTheory.OldSpace.slash_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:08:28.773831+00:00
-- url     : https://prove2.me/submissions/2fdfecf2-d1b4-4815-88c3-be808b4b26a8

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1Statement
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Definitions.hex_43.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpace
import Theorems.hex_68.hex_17.Thm_GlobalTheory_OldSpace_toGL_smul_coe
import Theorems.hex_f8.hex_5a.Thm_GlobalTheory_OldSpace_slash_toGL_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.OldSpace
namespace GlobalTheory.OldSpace
theorem _root_.solution (k : ℤ) (l : ℕ) (hl : 0 < l) (f : ℍ → ℂ) :
    f ∣[k] toGL !![(l : ℤ), 0; 0, (l : ℤ)] = ((l : ℂ) ^ (k - 2)) • f := by
  have hd : 0 < (!![(l : ℤ), 0; 0, (l : ℤ)]).det := by
    rw [Matrix.det_fin_two_of]
    have : (0 : ℤ) < l := by exact_mod_cast hl
    nlinarith
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  funext τ
  rw [slash_toGL_apply k _ hd]
  have hτ : toGL !![(l : ℤ), 0; 0, (l : ℤ)] • τ = τ := by
    ext1
    rw [toGL_smul_coe _ hd]
    simp
    field_simp
  rw [hτ, Matrix.det_fin_two_of]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [zero_mul, zero_add, sub_zero]
  have e2 : (l : ℂ) ^ (2 * (k - 1)) * (l : ℂ) ^ (-k) = (l : ℂ) ^ (k - 2) := by
    rw [← zpow_add₀ hl']; congr 1; ring
  rw [show ((l : ℂ) * l) = (l : ℂ) ^ (2 : ℤ) by rw [zpow_two], ← zpow_mul, mul_assoc, e2, mul_comm]
end GlobalTheory.OldSpace
