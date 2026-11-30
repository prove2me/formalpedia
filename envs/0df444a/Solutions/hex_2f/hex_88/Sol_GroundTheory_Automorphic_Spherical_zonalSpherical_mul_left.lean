-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.zonalSpherical_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:23.861103+00:00
-- url     : https://prove2.me/submissions/ca598da9-e435-41aa-9c70-39ecb682ca17

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra Parabolic AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue'
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z : Fin n → ℂˣ) {k : GL (Fin n) F} (hk : k ∈ integralGL F n)
    (g : GL (Fin n) F) : zonalSpherical μ z (k * g) = zonalSpherical μ z g := by
  haveI := Measures.isMulRightInvariant_GL F n μ
  simp only [zonalSpherical]
  congr 1
  have h := integral_mul_right_eq_self (μ := μ)
    (fun x => (integralGL F n : Set (GL (Fin n) F)).indicator (fun _ => (1 : ℂ)) (x * k⁻¹) *
      sphericalFun (paramChar F z) (x * g)) k
  simp only [mul_inv_cancel_right] at h
  rw [show (fun x => (integralGL F n : Set (GL (Fin n) F)).indicator (fun _ => (1 : ℂ)) x *
      sphericalFun (paramChar F z) (x * (k * g))) = fun x =>
      (integralGL F n : Set (GL (Fin n) F)).indicator (fun _ => (1 : ℂ)) x *
      sphericalFun (paramChar F z) (x * k * g) by simp only [mul_assoc], h]
  congr 1
  funext x
  congr 1
  have : x * k⁻¹ ∈ integralGL F n ↔ x ∈ integralGL F n :=
    ⟨fun h => by simpa using mul_mem h hk, fun h => mul_mem h ((integralGL F n).inv_mem hk)⟩
  by_cases hx : x ∈ integralGL F n
  · rw [Set.indicator_of_mem (show x * k⁻¹ ∈ (integralGL F n : Set (GL (Fin n) F)) from this.2 hx),
      Set.indicator_of_mem (show x ∈ (integralGL F n : Set (GL (Fin n) F)) from hx)]
  · rw [Set.indicator_of_notMem (show x * k⁻¹ ∉ (integralGL F n : Set (GL (Fin n) F)) from
      fun h => hx (this.1 h)),
      Set.indicator_of_notMem (show x ∉ (integralGL F n : Set (GL (Fin n) F)) from hx)]
end GroundTheory.Automorphic.Spherical
