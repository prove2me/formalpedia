-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.zetaIntegral_sphericalCoeff_of_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:23:58.385536+00:00
-- url     : https://prove2.me/submissions/c98bee98-1f75-48a5-898b-c51cb7229f9d

import Mathlib
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
import Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
import Theorems.hex_8c.hex_15.Thm_GroundTheory_Automorphic_GodementJacquet_norm_lt_one_of_summable
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_da.hex_b6.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_norm
import Theorems.hex_b4.hex_a0.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_integral_shell
import Theorems.hex_a7.hex_a1.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_sum_antidiagonalTuple
import Theorems.hex_ba.hex_44.Thm_GroundTheory_Automorphic_GodementJacquet_integral_mul_matrixCoeff_of_isSatakeParameter
import Theorems.hex_f4.hex_1d.Thm_GroundTheory_Automorphic_GodementJacquet_integral_shell_integralIndicator
import Theorems.hex_0f.hex_3a.Thm_GroundTheory_Automorphic_GodementJacquet_integral_shell_integralIndicator_of_neg
import Theorems.hex_6d.hex_53.Thm_GroundTheory_Automorphic_GodementJacquet_qs_shift_pow_mul_sqrtQ
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_a7.hex_ee.Thm_GroundTheory_Automorphic_Spherical_evalAt_satakeTransform_integralHecke
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric
open scoped ValuativeRel
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Polynomial Spherical HeckeAlgebra
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
    {z : Fin n → ℂˣ} (hz : IsSatakeParameter π μ z) {v₀ : V}
    (hv₀ : v₀ ∈ fixedVectors π (integralGL F n)) {ℓ₀ : Module.Dual ℂ V} (hℓ₀ : ℓ₀ v₀ = 1) {s : ℂ}
    (hI : Integrable (fun g : GL (Fin n) F ↦ integralIndicator F n (g : Matrix (Fin n) (Fin n) F) *
      matrixCoeff π v₀ ℓ₀ g * detPow g (s + ((n : ℂ) - 1) / 2)) μ) :
    (∀ i, ‖(z i : ℂ) * qs F s‖ < 1) ∧
      zetaIntegral μ (integralIndicator F n) (matrixCoeff π v₀ ℓ₀) s =
        (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) * ∏ i, (1 - (z i : ℂ) * qs F s)⁻¹ := by
  set H : GL (Fin n) F → ℂ := fun g : GL (Fin n) F ↦ integralIndicator F n (g : Matrix (Fin n) (Fin n) F) *
      matrixCoeff π v₀ ℓ₀ g * detPow g (s + ((n : ℂ) - 1) / 2) with hHdef
  set w : Fin n → ℂ := fun i ↦ (z i : ℂ) * qs F s with hwdef
  set c : ℂ := (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) with hcdef
  have hcpos : 0 < μ.real (integralGL F n : Set (GL (Fin n) F)) :=
    ENNReal.toReal_pos ((isOpen_integralGL F n).measure_pos μ ⟨1, (integralGL F n).one_mem⟩).ne'
      (isCompact_integralGL F n).measure_lt_top.ne
  have hterm : ∀ m : ℕ, ∫ g in {g : GL (Fin n) F | ordDet g = (m : ℤ)}, H g ∂μ = c * homSum n w m := by
    intro m
    rw [hHdef, integral_shell_integralIndicator, integral_mul_matrixCoeff_of_isSatakeParameter hz hv₀,
      hℓ₀, mul_one, evalAt_satakeTransform_integralHecke]
    have hprod : ∀ l ∈ Finset.Nat.antidiagonalTuple n m,
        ∏ i, ((z i : ℂ) * qs F s) ^ l i = qs F s ^ m * ∏ i, (z i : ℂ) ^ l i := by
      intro l hl
      rw [← Finset.Nat.mem_antidiagonalTuple.1 hl]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    rw [homSum, Finset.sum_congr rfl hprod, ← Finset.mul_sum, ← qs_shift_pow_mul_sqrtQ (n := n) s m]
    ring

  have hnorm : Summable fun m : ℕ ↦ ‖homSum n w m‖ := by
    have hIn : Integrable (fun g ↦ ((‖H g‖ : ℝ) : ℂ)) μ := hI.norm.ofReal
    have h1 := (hasSum_integral_shell μ hIn).summable
    have h2 : Summable fun k : ℤ ↦ ∫ g in {g : GL (Fin n) F | ordDet g = k}, ‖H g‖ ∂μ := by
      rw [← Complex.summable_ofReal]
      refine h1.congr fun k ↦ ?_
      exact integral_complex_ofReal
    have h3 := h2.comp_injective Nat.cast_injective
    refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
      (h3.mul_left (μ.real (integralGL F n : Set (GL (Fin n) F)))⁻¹)
    have hle := norm_integral_le_integral_norm (μ := μ.restrict {g : GL (Fin n) F | ordDet g = (m : ℤ)}) H
    rw [hterm m, norm_mul, hcdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos] at hle
    simp only [Function.comp_apply]
    rw [le_inv_mul_iff₀ hcpos]
    exact hle
  have hw := norm_lt_one_of_summable hnorm
  refine ⟨hw, ?_⟩
  have hsum := hasSum_integral_shell μ hI
  rw [← (Nat.cast_injective (R := ℤ)).hasSum_iff fun k hk ↦ by
    have hk' : k < 0 := by
      by_contra hc
      exact hk ⟨k.toNat, Int.toNat_of_nonneg (not_lt.1 hc)⟩
    exact integral_shell_integralIndicator_of_neg μ _ _ hk'] at hsum
  have hfun : ((fun k : ℤ ↦ ∫ g in {g : GL (Fin n) F | ordDet g = k},
      integralIndicator F n (g : Matrix (Fin n) (Fin n) F) * matrixCoeff π v₀ ℓ₀ g *
        detPow g (s + ((n : ℂ) - 1) / 2) ∂μ) ∘ Nat.cast) = fun m : ℕ ↦ c * homSum n w m :=
    funext hterm
  rw [hfun] at hsum
  rw [zetaIntegral]
  have hgen := (hasSum_sum_antidiagonalTuple hw).mul_left c
  exact hsum.unique hgen
end GroundTheory.Automorphic.GodementJacquet
