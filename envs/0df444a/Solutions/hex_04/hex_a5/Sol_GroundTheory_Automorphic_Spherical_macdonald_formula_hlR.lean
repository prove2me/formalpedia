-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.macdonald_formula_hlR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:00:31.858385+00:00
-- url     : https://prove2.me/submissions/5f9833f5-171e-4929-9fc9-fec7e9b9c12c

import Mathlib
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Theorems.hex_9b.hex_a8.Thm_GroundTheory_Automorphic_Spherical_injective_qInv_pow
import Theorems.hex_90.hex_45.Thm_GroundTheory_Automorphic_Spherical_halfModulus_mul_recursion
import Theorems.hex_c3.hex_7a.Thm_GroundTheory_Automorphic_Spherical_halfModulus_hlR_swap
import Theorems.hex_c8.hex_5a.Thm_GroundTheory_Automorphic_Spherical_evalAt_esymmL_self_ne_zero
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b8.hex_65.Thm_GroundTheory_Automorphic_Spherical_eq_zero_of_recursion
import Theorems.hex_78.hex_ca.Thm_GroundTheory_Automorphic_Spherical_esymmL_mul_hlR
import Theorems.hex_06.hex_d0.Thm_GroundTheory_Automorphic_Spherical_exists_perm_antitone
import Theorems.hex_0f.hex_48.Thm_GroundTheory_Automorphic_Spherical_hlR_zero
import Theorems.hex_15.hex_28.Thm_GroundTheory_Automorphic_Spherical_kappa_pos
import Theorems.hex_7c.hex_c4.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_one
import Theorems.hex_ee.hex_82.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_recursion
import Theorems.hex_1d.hex_76.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_torusPow_comp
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
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z : Fin n → ℂˣ) {l : Fin n → ℤ} (hl : Antitone l) :
    vPoly n ((qF F : ℂ))⁻¹ * zonalSpherical μ z (torusPow F n l) =
      halfModulus F l * evalAt z (hlR ((qF F : ℂ))⁻¹ l) := by
  set t : ℂ := ((qF F : ℂ))⁻¹
  set f : (Fin n → ℤ) → ℂ := fun m =>
    vPoly n t * zonalSpherical μ z (torusPow F n m) - halfModulus F m * evalAt z (hlR t m) with hf
  have hswap : ∀ (m : Fin n → ℤ) (i j : Fin n), (j : ℕ) = i + 1 → m j = m i + 1 →
      f (m ∘ Equiv.swap i j) = f m := by
    intro m i j hij hm
    simp only [hf]
    rw [zonalSpherical_torusPow_comp, halfModulus_hlR_swap z hij hm]
  have key := eq_zero_of_recursion (fun S => (kappa F S : ℝ)) (fun S => by exact_mod_cast kappa_pos S)
    (fun r => sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r))
    (by
      rw [Nat.sub_self, mul_zero, pow_zero, one_mul]
      exact evalAt_esymmL_self_ne_zero z)
    f
    (by
      intro m hm r hr
      have h1 := zonalSpherical_recursion (μ := μ) z hm hr
      have h2 := halfModulus_mul_recursion (F := F) (hlR t) (fun r l => esymmL_mul_hlR t r l) z hr m
      simp only [hf, Complex.ofReal_natCast]
      calc _ = vPoly n t * (sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r) *
              zonalSpherical μ z (torusPow F n m)) -
            sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r) *
              (halfModulus F m * evalAt z (hlR t m)) := by ring
        _ = _ := by
          rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun S _ => by ring)
    (fun m hm S => Or.inr (by
      obtain ⟨σ, hσ, hfσ⟩ := exists_perm_antitone f hswap hm S
      exact ⟨σ, hσ, hfσ.symm⟩))
    (by
      simp only [hf, torusPow_zero, zonalSpherical_one, halfModulus_zero, one_mul, mul_one]
      rw [hlR_zero t injective_qInv_pow, AlgHom.commutes]
      simp)
  exact sub_eq_zero.1 (key l hl)
end GroundTheory.Automorphic.Spherical
