-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.eq_shiftBlock_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:18:47.795577+00:00
-- url     : https://prove2.me/submissions/e1770409-1098-4921-b791-7aeab71fddba

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Theorems.hex_17.hex_6f.Thm_GroundTheory_Automorphic_GodementJacquet_eq_zeroBlock_of_invariant
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {Ψ : Matrix (Fin n) (Fin n) F → ℂ} {r : ℕ}
    (hinv : ∀ X Y : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) →
      (∀ i j, β i ≠ β j → Y i j = 0) →
      (∀ i j, ∃ a ∈ 𝒪[F], Y i j = (uniformizer F : F) ^ r * a) → Ψ (X + Y) = Ψ X)
    {b : Set.range β} {X : Matrix (Fin n) (Fin n) F} (hX : ∀ i j, β i ≠ β j → X i j = 0)
    (hsmall : BlockSmall b ((r : ℤ) + 1) X) : Ψ X = shiftBlock b Ψ X := by
  have hϖ := Cartan.uniformizer_ne_zero F
  have hX' : ∀ i j, β i ≠ β j →
      ((((blockUnif F b)⁻¹ : levi F n β) : GL (Fin n) F) * X : Matrix (Fin n) (Fin n) F) i j = 0 :=
    fun i j h => by rw [blockUnif_inv_mul_apply, hX i j h, mul_zero]
  have h1 : BlockSmall b r X := fun i j hi => by
    have := Subring.mul_mem _ (Subring.pow_mem _ (GLnLocal.uniformizer F).2 1) (hsmall i j hi)
    rwa [← mul_assoc, pow_one, ← zpow_one_add₀ hϖ, show (1 : ℤ) + -((r : ℤ) + 1) = -(r : ℤ) by ring]
      at this
  have h2 : BlockSmall b r ((((blockUnif F b)⁻¹ : levi F n β) : GL (Fin n) F) * X :
      Matrix (Fin n) (Fin n) F) := fun i j hi => by
    rw [blockUnif_inv_mul_apply, ← mul_assoc, ← zpow_add₀ hϖ]
    have hind : blockIndicator b i = 1 := by simp [blockIndicator, hi]
    rw [hind, show -(r : ℤ) + -1 = -((r : ℤ) + 1) by ring]
    exact hsmall i j hi
  have hz : zeroBlock b ((((blockUnif F b)⁻¹ : levi F n β) : GL (Fin n) F) * X :
      Matrix (Fin n) (Fin n) F) = zeroBlock b X := by
    ext i j
    simp only [zeroBlock]
    split_ifs with hi
    · rfl
    · rw [blockUnif_inv_mul_apply]
      have hind : blockIndicator b i = 0 := by simp [blockIndicator, hi]
      rw [hind, neg_zero, zpow_zero, one_mul]
  rw [eq_zeroBlock_of_invariant hinv hX h1, shiftBlock, eq_zeroBlock_of_invariant hinv hX' h2, hz]
end GroundTheory.Automorphic.GodementJacquet
