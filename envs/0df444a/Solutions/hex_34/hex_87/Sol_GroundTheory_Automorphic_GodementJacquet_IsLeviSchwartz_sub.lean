-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsLeviSchwartz.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:33:02.736045+00:00
-- url     : https://prove2.me/submissions/3203b476-061d-4185-8d6b-21610aa09431

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
namespace IsLeviSchwartz
theorem _root_.solution {Ψ₁ Ψ₂ : Matrix (Fin n) (Fin n) F → ℂ} (h₁ : IsLeviSchwartz β Ψ₁)
    (h₂ : IsLeviSchwartz β Ψ₂) : IsLeviSchwartz β (Ψ₁ - Ψ₂) := by
  obtain ⟨r₁, A₁, hi₁, hs₁⟩ := h₁
  obtain ⟨r₂, A₂, hi₂, hs₂⟩ := h₂
  have hweak : ∀ {r r' : ℕ}, r ≤ r' → ∀ y : F, (∃ a ∈ 𝒪[F], y = (uniformizer F : F) ^ r' * a) →
      ∃ a ∈ 𝒪[F], y = (uniformizer F : F) ^ r * a := by
    rintro r r' hr y ⟨a, ha, rfl⟩
    refine ⟨(uniformizer F : F) ^ (r' - r) * a, Subring.mul_mem _
      (Subring.pow_mem _ (GLnLocal.uniformizer F).2 _) ha, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
  have hweakA : ∀ {A A' : ℕ}, A ≤ A' → ∀ y : F, (uniformizer F : F) ^ A * y ∈ 𝒪[F] →
      (uniformizer F : F) ^ A' * y ∈ 𝒪[F] := by
    intro A A' hA y hy
    rw [← Nat.add_sub_cancel' hA, pow_add, mul_comm ((uniformizer F : F) ^ A), mul_assoc]
    exact Subring.mul_mem _ (Subring.pow_mem _ (GLnLocal.uniformizer F).2 _) hy
  refine ⟨max r₁ r₂, max A₁ A₂, fun X Y hX hY hYs => ?_, fun X hX h0 i j => ?_⟩
  · simp only [Pi.sub_apply]
    rw [hi₁ X Y hX hY fun i j => hweak (le_max_left _ _) _ (hYs i j),
      hi₂ X Y hX hY fun i j => hweak (le_max_right _ _) _ (hYs i j)]
  · simp only [Pi.sub_apply] at h0
    by_cases h1 : Ψ₁ X = 0
    · rw [h1, zero_sub, neg_ne_zero] at h0
      exact hweakA (le_max_right _ _) _ (hs₂ X hX h0 i j)
    · exact hweakA (le_max_left _ _) _ (hs₁ X hX h1 i j)
end IsLeviSchwartz
end GroundTheory.Automorphic.GodementJacquet
