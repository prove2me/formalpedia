-- Prove2me | Definitions.hex_cc.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_TsumNormEisensteinTranslate
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_TsumNormEisensteinTranslate
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:05:35.603865+00:00
-- url     : https://prove2.me/theorems/cc291bb8-9e3e-4257-8857-5cab25cb3c0b
-- title:
--   Tsum Norm Eisenstein Translate
-- statement:
--   Definitions and structural lemmas for Tsum Norm Eisenstein Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/TsumNormEisensteinTranslate.lean

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_9e.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisSlash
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
noncomputable section
open UpperHalfPlane EisensteinSeries CongruenceSubgroup Matrix Filter Complex ModularForm
open scoped MatrixGroups ModularForm Manifold
namespace UpperTheory.V.Sd
def gS (S : Set (Fin 2 → ℤ)) (k : ℤ) (z : ℍ) : ℂ := ∑' x : S, eisSummand k x z
def vE (γ : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := v ᵥ* γ.1
  invFun v := v ᵥ* (γ⁻¹).1
  left_inv v := by
    have : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    simp only [vecMul_vecMul, this, vecMul_one]
  right_inv v := by
    have : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    simp only [vecMul_vecMul, this, vecMul_one]
end UpperTheory.V.Sd


