-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.integral_minusculeHecke_mul_sphericalWhittaker_torusPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:57:14.951426+00:00
-- url     : https://prove2.me/submissions/115e0b06-4f7f-41e2-9d7c-818585be36f3

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Theorems.hex_aa.hex_35.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_left
import Theorems.hex_90.hex_92.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_right
import Theorems.hex_ea.hex_56.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_torusPow
import Theorems.hex_f4.hex_e7.Thm_GroundTheory_Automorphic_Spherical_sum_psiN_conj_unipC_eq_zero
import Theorems.hex_a2.hex_6d.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_torusPow_add_lamS
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_ac.hex_c1.Thm_GroundTheory_Automorphic_Iwasawa_diagGL_mul_mul_inv_mem_unipotent
import Theorems.hex_d1.hex_a4.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_neg
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_0f.hex_3a.Thm_GroundTheory_Automorphic_Spherical_esymmL_mul_schur
import Theorems.hex_f6.hex_fb.Thm_GroundTheory_Automorphic_Spherical_evalAt_satakeTransform_minusculeHecke
import Theorems.hex_7e.hex_8f.Thm_GroundTheory_Automorphic_Spherical_exists_lt_succ_of_not_antitone
import Theorems.hex_90.hex_45.Thm_GroundTheory_Automorphic_Spherical_halfModulus_mul_recursion
import Theorems.hex_b8.hex_8b.Thm_GroundTheory_Automorphic_Spherical_integral_minusculeHecke_mul
import Theorems.hex_e1.hex_93.Thm_GroundTheory_Automorphic_Spherical_lamS_apply
import Theorems.hex_0b.hex_6c.Thm_GroundTheory_Automorphic_Spherical_psiN_eq_one_of_mem
import Theorems.hex_1a.hex_30.Thm_GroundTheory_Automorphic_Spherical_torusPow_conj_unipC_mem
import Theorems.hex_f6.hex_52.Thm_GroundTheory_Automorphic_Spherical_torusPow_mul_gMat
import Theorems.hex_ca.hex_f5.Thm_GroundTheory_Automorphic_Spherical_unipC_mem_unipotent
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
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
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue''
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ψ₀ : AddChar F ℂ}
    (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1) (hψ₁ : ∃ x : F, π * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) (z : Fin n → ℂˣ)
    {r : ℕ} (hr : r ≤ n) (l : Fin n → ℤ) :
    ∫ x, (minusculeHecke μ r : HeckeAlgebra μ) x * sphericalWhittaker ψ₀ z (torusPow F n l * x) ∂μ =
      evalAt z (satakeTransform μ (minusculeHecke μ r)) * sphericalWhittaker ψ₀ z (torusPow F n l) := by
  rw [integral_minusculeHecke_mul (fun g k hk => sphericalWhittaker_mul_right hψ₀ z g hk),
    evalAt_satakeTransform_minusculeHecke z hr]
  have hterm : ∀ S : Finset (Fin n), ∑ c : Pairs S → 𝓀[F],
      sphericalWhittaker ψ₀ z (torusPow F n l * gMat S c) =
      (∑ c : Pairs S → 𝓀[F], Whittaker.psiN ψ₀ (torusPow F n l * unipC S c * torusPow F n (-l))) *
        sphericalWhittaker ψ₀ z (torusPow F n (l + lamS S)) := by
    intro S
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hN : torusPow F n l * unipC S c * torusPow F n (-l) ∈ unipotent F n := by
      rw [torusPow_neg, torusPow]
      exact diagGL_mul_mul_inv_mem_unipotent F n (unipC_mem_unipotent S c) _
    rw [torusPow_mul_gMat, sphericalWhittaker_mul_left hψ₀ z hN]
  simp only [hterm]
  by_cases hl : Antitone l
  · have hone : ∀ S : Finset (Fin n), ∑ c : Pairs S → 𝓀[F],
        Whittaker.psiN ψ₀ (torusPow F n l * unipC S c * torusPow F n (-l)) = (kappa F S : ℂ) := by
      intro S
      rw [Finset.sum_congr rfl fun c _ => psiN_eq_one_of_mem hψ₀ (torusPow_conj_unipC_mem hl S c),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, kappa, Nat.card_eq_fintype_card]
    simp only [hone, sphericalWhittaker_torusPow_add_lamS hψ₀ z hl]
    rw [← halfModulus_mul_recursion schur (fun r l => esymmL_mul_schur r l) z hr l,
      sphericalWhittaker_torusPow hψ₀, if_pos hl]
    ring
  · rw [sphericalWhittaker_torusPow hψ₀, if_neg hl, mul_zero]
    rw [Finset.sum_eq_zero, mul_zero]
    intro S _
    by_cases hant : Antitone (l + lamS S)
    · obtain ⟨i, j, hij, hlt⟩ := exists_lt_succ_of_not_antitone hl
      have hle : (l + lamS S) j ≤ (l + lamS S) i := hant (Fin.le_def.2 (by omega))
      simp only [Pi.add_apply, lamS_apply] at hle
      have hiS : i ∈ S := by
        by_contra h
        rw [if_neg h] at hle
        split_ifs at hle <;> omega
      have hjS : j ∉ S := by
        intro h
        rw [if_pos h, if_pos hiS] at hle
        omega
      have hlj : l j = l i + 1 := by
        rw [if_pos hiS, if_neg hjS] at hle
        omega
      rw [sum_psiN_conj_unipC_eq_zero hψ₀ hψ₁ hij hiS hjS hlj, zero_mul]
    · rw [sphericalWhittaker_torusPow hψ₀, if_neg hant, mul_zero]
end GroundTheory.Automorphic.Spherical
