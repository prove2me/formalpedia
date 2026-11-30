-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.H.mac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:03:02.098517+00:00
-- url     : https://prove2.me/submissions/ad303c81-c9d2-4e34-b290-e85b901d9cc9

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_c4.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoVol
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoShape
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_Mac
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_5d.hex_4b.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_iwahori
import Theorems.hex_10.hex_ad.Thm_GroundTheory_Automorphic_GLnLocal_isOpen_iwahori
import Theorems.hex_d6.hex_86.Thm_GroundTheory_Automorphic_GLnLocal_iwahori_le_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_04.hex_a5.Thm_GroundTheory_Automorphic_Spherical_macdonald_formula_hlR
import Theorems.hex_2f.hex_88.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_mul_left
import Theorems.hex_96.hex_17.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_mul_right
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
import Theorems.hex_c9.hex_e6.Thm_UpperTheory_ConvolutionTheory_H_dcoShape
import Theorems.hex_21.hex_65.Thm_UpperTheory_ConvolutionTheory_H_dcoVol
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
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
namespace UpperTheory.ConvolutionTheory.H
theorem _root_.solution :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] (z : Fin n → ℂˣ) (a : Fin n → ℤ), Antitone a →
      vPoly n ((qF F : ℂ))⁻¹ * ∫ g, th μ a g * zonalSpherical μ z g ∂μ = evalAt z (hlR ((qF F : ℂ))⁻¹ a) := by
  intro F _ _ _ _ n _ _ μ _ z a ha
  have hm : MeasurableSet (dco F a) := by
    have h := ((dcoShape F n a ha).2.2.1.1.isOpen_fiber 1).measurableSet
    convert h using 1
    ext g
    by_cases hg : g ∈ dco F a <;> simp [uFn, hg]
  have hI : (μ.real (iwahori F n : Set (GL (Fin n) F)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (HeckeAlgebra.measureReal_compactOpen_pos μ (isCompact_iwahori F n) (isOpen_iwahori F n)).ne'
  have e : (fun g => th μ a g * zonalSpherical μ z g) = (dco F a).indicator fun _ =>
      halfModulus F a / (μ.real (iwahori F n : Set (GL (Fin n) F)) : ℂ) * zonalSpherical μ z (torusPow F n a) := by
    funext g
    by_cases hg : g ∈ dco F a
    · rw [Set.indicator_of_mem hg, th, Pi.smul_apply, uFn, Set.indicator_of_mem hg]
      obtain ⟨x, hx, y, hy, rfl⟩ := hg
      rw [zonalSpherical_mul_right z _ (iwahori_le_integralGL F n hy),
        zonalSpherical_mul_left z (iwahori_le_integralGL F n hx)]
      simp
    · simp [th, uFn, hg]
  rw [e, integral_indicator_const _ hm, Complex.real_smul]
  have h1 := macdonald_formula_hlR (μ := μ) z ha
  have h2 := dcoVol F n μ a ha
  apply mul_right_cancel₀ hI
  calc _ = (μ.real (dco F a) : ℂ) * halfModulus F a *
        (vPoly n ((qF F : ℂ))⁻¹ * zonalSpherical μ z (torusPow F n a)) := by field_simp
    _ = _ := by rw [h1, ← h2]; ring
end UpperTheory.ConvolutionTheory.H
