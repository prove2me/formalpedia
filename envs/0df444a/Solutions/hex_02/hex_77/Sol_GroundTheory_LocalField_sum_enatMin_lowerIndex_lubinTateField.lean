-- Prove2me | solution 1 for GroundTheory.LocalField.sum_enatMin_lowerIndex_lubinTateField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:06:13.970311+00:00
-- url     : https://prove2.me/submissions/5b0f0c76-ac86-4abc-8ace-04f95c81eb81

import Mathlib
import Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_db.hex_90.Def_GroundTheory_LocalFields_SeparableClosureValuation
import Definitions.hex_4f.hex_29.Def_GroundTheory_LocalFields_Monogenic
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Theorems.hex_1b.hex_76.Thm_GroundTheory_LocalField_lowerIndex_lubinTateField_cases
import Theorems.hex_7c.hex_8d.Thm_GroundTheory_LocalField_index_lubinTateUnitSubgroup
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero



set_option autoImplicit false
noncomputable section
open ValuativeRel IsDiscreteValuationRing GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField
theorem _root_.solution (hf : IsLubinTateSeries π f) {n k : ℕ} (hk : k < n) :
    ∑ σ : lubinTateField Ω hπ hf n ≃ₐ[K] lubinTateField Ω hπ hf n,
        enatMin (lowerIndex K (lubinTateField Ω hπ hf n) σ) ((Nat.card 𝓀[K] : ℝ) ^ k) =
      (k + 1) * Nat.card (lubinTateField Ω hπ hf n ≃ₐ[K] lubinTateField Ω hπ hf n) := by
  classical
  have hq : 1 ≤ Nat.card 𝓀[K] := Finite.one_lt_card.le
  have hqR : (1 : ℝ) ≤ Nat.card 𝓀[K] := by exact_mod_cast hq
  induction k with
  | zero =>
    have h1 : ∀ σ : lubinTateField Ω hπ hf n ≃ₐ[K] lubinTateField Ω hπ hf n,
        enatMin (lowerIndex K (lubinTateField Ω hπ hf n) σ) ((Nat.card 𝓀[K] : ℝ) ^ 0) = 1 := by
      intro σ
      rcases lowerIndex_lubinTateField_cases hπ hf σ with rfl | ⟨m, -, hi, -⟩
      · simp
      · rw [hi, enatMin_coe, pow_zero]
        push_cast
        exact min_eq_right (one_le_pow₀ hqR)
    simp_rw [h1]
    simp [Nat.card_eq_fintype_card]
  | succ k ih =>
    have h1 : ∀ σ : lubinTateField Ω hπ hf n ≃ₐ[K] lubinTateField Ω hπ hf n,
        enatMin (lowerIndex K (lubinTateField Ω hπ hf n) σ) ((Nat.card 𝓀[K] : ℝ) ^ (k + 1)) =
          enatMin (lowerIndex K (lubinTateField Ω hπ hf n) σ) ((Nat.card 𝓀[K] : ℝ) ^ k) +
            (if σ ∈ lubinTateUnitSubgroup hπ hf n (k + 1) then 1 else 0) *
              ((Nat.card 𝓀[K] : ℝ) ^ (k + 1) - (Nat.card 𝓀[K] : ℝ) ^ k) := by
      intro σ
      rcases lowerIndex_lubinTateField_cases hπ hf σ with rfl | ⟨m, -, hi, hS⟩
      · simp [(lubinTateUnitSubgroup hπ hf n (k + 1)).one_mem]
      · rw [hi, enatMin_coe, enatMin_coe, hS]
        push_cast
        by_cases hkm : k + 1 ≤ m
        · rw [if_pos hkm, min_eq_right (pow_le_pow_right₀ hqR hkm),
            min_eq_right (pow_le_pow_right₀ hqR (by omega))]
          ring
        · rw [if_neg hkm, min_eq_left (pow_le_pow_right₀ hqR (by omega)),
            min_eq_left (pow_le_pow_right₀ hqR (by omega))]
          ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ih (by omega), ← Finset.sum_mul, Finset.sum_boole, card_filter_mem]
    have hidx := index_lubinTateUnitSubgroup hπ hf (show k + 1 ≤ n by omega) (Ω := Ω)
    rw [index_unitFiltration K (by omega : 1 ≤ k + 1)] at hidx
    have hc := Subgroup.card_mul_index (lubinTateUnitSubgroup hπ hf n (k + 1) (Ω := Ω))
    rw [hidx] at hc
    have hcR : (Nat.card (lubinTateUnitSubgroup hπ hf n (k + 1) (Ω := Ω)) : ℝ) *
        (((Nat.card 𝓀[K] : ℝ) - 1) * (Nat.card 𝓀[K] : ℝ) ^ k) =
          Nat.card (lubinTateField Ω hπ hf n ≃ₐ[K] lubinTateField Ω hπ hf n) := by
      rw [← hc]
      push_cast [Nat.cast_sub hq]
      simp
    rw [show (Nat.card 𝓀[K] : ℝ) ^ (k + 1) - (Nat.card 𝓀[K] : ℝ) ^ k =
      ((Nat.card 𝓀[K] : ℝ) - 1) * (Nat.card 𝓀[K] : ℝ) ^ k by ring, hcR]
    push_cast
    ring
end GroundTheory.LocalField
