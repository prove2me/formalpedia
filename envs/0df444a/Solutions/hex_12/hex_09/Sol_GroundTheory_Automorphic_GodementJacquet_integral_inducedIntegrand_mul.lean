-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integral_inducedIntegrand_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:55:24.413066+00:00
-- url     : https://prove2.me/submissions/7bbae76f-077d-4f87-8465-85f08b7541b7

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Theorems.hex_8c.hex_4d.Thm_GroundTheory_Automorphic_GodementJacquet_coe_leviSqrtModular
import Theorems.hex_89.hex_f1.Thm_GroundTheory_Automorphic_GodementJacquet_inducedIntegrand_parabolicMk_mul
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_ae.hex_35.Thm_GroundTheory_Automorphic_GodementJacquet_integral_haarParabolic
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ𝔪 : Measure (LeviIndex n β → F))
    (μ𝔫 : Measure (UnipotentIndex n β → F)) [μ𝔪.IsAddHaarMeasure] [μ𝔫.IsAddHaarMeasure]
    [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
    {Φ : Matrix (Fin n) (Fin n) F → ℂ}
    {φ : GL (Fin n) F → W} (hφ : φ ∈ parabolicIndSpace F n β σ) (ℓ : Module.Dual ℂ W) (s : ℂ)
    {y : GL (Fin n) F} (hy : y ∈ integralGL F n)
    (hint : Integrable (fun p : blockUpper F n β => inducedIntegrand Φ φ ℓ s ((p : GL (Fin n) F) * y))
      (haarParabolic (parabolicMeasure β μ𝔪 μ𝔫))) :
    ∫ p, inducedIntegrand Φ φ ℓ s ((p : GL (Fin n) F) * y)
        ∂(haarParabolic (parabolicMeasure β μ𝔪 μ𝔫)) =
      ∫ m, leviIntegrand σ (leviRatio β * leviSqrtModular β)
          (fun X => ∫ u, Φ ((X + unipMatrix F u) * (y : Matrix (Fin n) (Fin n) F)) ∂μ𝔫)
          (φ y) ℓ s m ∂(haarLevi β μ𝔪) := by
  rw [integral_haarParabolic μ𝔪 μ𝔫 hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  simp only
  simp_rw [inducedIntegrand_parabolicMk_mul hφ ℓ s hy m]
  rw [integral_mul_const]
  simp only [leviIntegrand, MonoidHom.mul_apply, NNReal.coe_mul, Complex.ofReal_mul,
    coe_leviSqrtModular]
  ring
end GroundTheory.Automorphic.GodementJacquet
