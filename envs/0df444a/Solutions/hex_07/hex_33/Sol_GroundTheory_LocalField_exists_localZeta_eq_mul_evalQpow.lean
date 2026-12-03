-- Prove2me | solution 1 for GroundTheory.LocalField.exists_localZeta_eq_mul_evalQpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:01:02.733735+00:00
-- url     : https://prove2.me/submissions/4cd1feb2-6175-4b56-8d34-8eb43e4d9565

import Mathlib
import Definitions.hex_f5.hex_28.Def_GroundTheory_LocalFields_LocalZetaChar
import Definitions.hex_f8.hex_e2.Def_GroundTheory_LocalFields_LocalZetaIntegral
import Theorems.hex_98.hex_4a.Thm_GroundTheory_LocalField_evalQpow_C_mul_T
import Theorems.hex_7e.hex_6b.Thm_GroundTheory_LocalField_evalQpow_add
import Theorems.hex_be.hex_72.Thm_GroundTheory_LocalField_evalQpow_mul
import Theorems.hex_da.hex_37.Thm_GroundTheory_LocalField_evalQpow_sub
import Theorems.hex_67.hex_56.Thm_GroundTheory_LocalField_evalQpow_one
import Theorems.hex_0f.hex_53.Thm_GroundTheory_LocalField_evalQpow_sum
import Theorems.hex_74.hex_1f.Thm_GroundTheory_LocalField_localLFactor_of_isUnramified
import Theorems.hex_ba.hex_9f.Thm_GroundTheory_LocalField_localLFactor_of_not_isUnramified
import Theorems.hex_ab.hex_0b.Thm_GroundTheory_LocalField_one_sub_quasiChar_unifUnit_mul_qpow_ne_zero
import Theorems.hex_75.hex_e0.Thm_GroundTheory_LocalField_localZeta_eq_sum
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_8b.hex_66.Thm_GroundTheory_LocalField_exists_invariant_of_mem_schwartzBruhat
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
variable {f : K → ℂ} {χ : Kˣ →* ℂˣ}
namespace GroundTheory.LocalField
theorem _root_.solution (hf : f ∈ schwartzBruhat K) (hχ : Continuous χ) :
    ∃ P : LaurentPolynomial ℂ, ∀ s : ℂ, -quasiCharExponent χ < s.re →
      localZeta f χ s = localLFactor χ s * evalQpow K P s := by
  obtain ⟨N₀, M, hN₀, hM⟩ := exists_invariant_of_mem_schwartzBruhat hf
  set N := max N₀ M
  have hMN : M ≤ N := le_max_right _ _
  have hN : ∀ x ∈ valBall K N, f x = f 0 := fun x hx => by
    have := hN₀ 0 x (valBall_antitone (le_max_left _ _) hx)
    rwa [zero_add] at this
  let Z : ℤ → ℂ := fun k => ∫ u in ordShell K k, f u * ((χ u : ℂˣ) : ℂ) ∂multHaar K
  let Q : LaurentPolynomial ℂ :=
    ∑ k ∈ Finset.Ico M N, LaurentPolynomial.C (Z k) * LaurentPolynomial.T k
  have hQ : ∀ s, evalQpow K Q s = ∑ k ∈ Finset.Ico M N, Z k * ((residueCard K : ℂ) ^ (-s)) ^ k :=
    fun s => by simp only [Q, evalQpow_sum, evalQpow_C_mul_T]
  by_cases hu : IsUnramifiedChar χ
  · set α := ((χ (unifUnit K) : ℂˣ) : ℂ)
    refine ⟨(1 - LaurentPolynomial.C α * LaurentPolynomial.T 1) * Q +
      LaurentPolynomial.C (f 0 * α ^ N) * LaurentPolynomial.T N, fun s hs => ?_⟩
    rw [localZeta_eq_sum hf hχ hMN hM hN hs, if_pos hu, localLFactor_of_isUnramified hu,
      evalQpow_add, evalQpow_mul, evalQpow_sub, evalQpow_one, evalQpow_C_mul_T, evalQpow_C_mul_T,
      hQ, zpow_one]
    have hne := one_sub_quasiChar_unifUnit_mul_qpow_ne_zero hχ hs
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_zpow]
    ring
  · refine ⟨Q, fun s hs => ?_⟩
    rw [localZeta_eq_sum hf hχ hMN hM hN hs, if_neg hu, localLFactor_of_not_isUnramified hu, hQ,
      add_zero, one_mul]
end GroundTheory.LocalField
