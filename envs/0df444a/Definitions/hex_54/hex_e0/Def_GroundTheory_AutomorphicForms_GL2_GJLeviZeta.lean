-- Prove2me | Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
-- name    : GroundTheory_AutomorphicForms_GL2_GJLeviZeta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:05.72625+00:00
-- url     : https://prove2.me/theorems/54e09348-3060-529f-9629-78ff7b1549e8
-- title:
--   GJLevi Zeta
-- statement:
--   Definitions and structural lemmas for GJLevi Zeta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZeta.lean

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_04.hex_59.Thm_GroundTheory_Automorphic_Parabolic_diagPow_neg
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
namespace GroundTheory.Automorphic
namespace GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
def leviIntegrand (σ : Representation ℂ (levi F n β) W) (θ : levi F n β →* ℝ≥0)
    (Ψ : Matrix (Fin n) (Fin n) F → ℂ) (w : W) (ℓ : Module.Dual ℂ W) (s : ℂ)
    (m : levi F n β) : ℂ :=
  Ψ ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * (θ m : ℂ) * detPow (m : GL (Fin n) F) s *
    ℓ (σ m w)
def BlockSmall (b : Set.range β) (t : ℤ) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j, blockOf β i = b → (uniformizer F : F) ^ (-t) * X i j ∈ 𝒪[F]
def shiftBlock (b : Set.range β) (Ψ : Matrix (Fin n) (Fin n) F → ℂ) :
    Matrix (Fin n) (Fin n) F → ℂ :=
  fun X => Ψ ((((blockUnif F b)⁻¹ : levi F n β) : GL (Fin n) F) * X)
theorem blockUnif_inv_mul_apply (b : Set.range β) (X : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    ((((blockUnif F b)⁻¹ : levi F n β) : GL (Fin n) F) * X : Matrix (Fin n) (Fin n) F) i j =
      (uniformizer F : F) ^ (-blockIndicator b i) * X i j := by
  have : ((((blockUnif F b)⁻¹ : levi F n β) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal fun i => (uniformizer F : F) ^ (-blockIndicator b i) := by
    rw [InvMemClass.coe_inv, blockUnif, ← diagPow_neg, Cartan.coe_diagPow]
    rfl
  rw [this, Matrix.diagonal_mul]
theorem blockIndicator_nonneg (b : Set.range β) (i : Fin n) : 0 ≤ blockIndicator b i := by
  simp only [blockIndicator]
  split_ifs <;> norm_num
theorem blockIndicator_le_one (b : Set.range β) (i : Fin n) : blockIndicator b i ≤ 1 := by
  simp only [blockIndicator]
  split_ifs <;> norm_num
theorem IsLeviSchwartz.shiftBlock {Ψ : Matrix (Fin n) (Fin n) F → ℂ} (hΨ : IsLeviSchwartz β Ψ)
    (b : Set.range β) : IsLeviSchwartz β (shiftBlock b Ψ) := by
  obtain ⟨r, A, hinv, hsupp⟩ := hΨ
  have hϖ := Cartan.uniformizer_ne_zero F
  have hbd : ∀ X : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) →
      ∀ i j, β i ≠ β j → ((((blockUnif F b)⁻¹ : levi F n β) : GL (Fin n) F) * X :
        Matrix (Fin n) (Fin n) F) i j = 0 := by
    intro X hX i j h
    rw [blockUnif_inv_mul_apply, hX i j h, mul_zero]
  refine ⟨r + 1, A + 1, fun X Y hX hY hYs => ?_, fun X hX h0 i j => ?_⟩
  · simp only [GodementJacquet.shiftBlock]
    rw [Matrix.mul_add]
    refine hinv _ _ (hbd X hX) (hbd Y hY) fun i j => ?_
    obtain ⟨a, ha, hYa⟩ := hYs i j
    refine ⟨(uniformizer F : F) ^ (1 - blockIndicator b i) * a, Subring.mul_mem _ ?_ ha, ?_⟩
    · have h0 : 0 ≤ 1 - blockIndicator b i := by linarith [blockIndicator_le_one b i]
      rw [← Int.toNat_of_nonneg h0, zpow_natCast]
      exact Subring.pow_mem _ (GLnLocal.uniformizer F).2 _
    · rw [blockUnif_inv_mul_apply, hYa, pow_succ]
      rw [show (uniformizer F : F) ^ (1 - blockIndicator b i) =
        (uniformizer F : F) ^ (1 : ℤ) * (uniformizer F : F) ^ (-blockIndicator b i) by
        rw [← zpow_add₀ hϖ]; ring_nf]
      rw [zpow_one]
      ring
  · have h := hsupp _ (hbd X hX) h0 i j
    rw [blockUnif_inv_mul_apply] at h
    have h1 : 0 ≤ 1 + blockIndicator b i := by linarith [blockIndicator_nonneg b i]
    have : (uniformizer F : F) ^ (1 + blockIndicator b i) *
        ((uniformizer F : F) ^ A * ((uniformizer F : F) ^ (-blockIndicator b i) * X i j)) =
        (uniformizer F : F) ^ (A + 1) * X i j := by
      rw [← mul_assoc, ← mul_assoc, ← zpow_natCast (uniformizer F : F) A, ← zpow_add₀ hϖ,
        ← zpow_add₀ hϖ, ← zpow_natCast]
      congr 2
      push_cast
      ring
    rw [← this]
    refine Subring.mul_mem _ ?_ h
    rw [← Int.toNat_of_nonneg h1, zpow_natCast]
    exact Subring.pow_mem _ (GLnLocal.uniformizer F).2 _
end GodementJacquet
end GroundTheory.Automorphic


