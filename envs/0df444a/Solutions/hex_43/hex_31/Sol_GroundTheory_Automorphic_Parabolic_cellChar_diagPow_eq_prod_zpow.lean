-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.cellChar_diagPow_eq_prod_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:18:52.148369+00:00
-- url     : https://prove2.me/submissions/e086166c-28db-469f-bf1e-7aead74de003

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_51.hex_30.Thm_GroundTheory_Automorphic_Parabolic_relVol_map_conj_diagPow
import Theorems.hex_85.hex_d7.Thm_GroundTheory_Automorphic_Parabolic_isPatternGroup_unipotentRadical
import Theorems.hex_77.hex_68.Thm_GroundTheory_Automorphic_Parabolic_isPatternGroup_cellUnipotent
import Theorems.hex_63.hex_ff.Thm_GroundTheory_Automorphic_Parabolic_unipotentCompactG_zero
import Theorems.hex_7a.hex_a4.Thm_GroundTheory_Automorphic_Parabolic_unipotentCompactG_zero_inf_cellUnipotent
import Theorems.hex_4b.hex_cb.Thm_GroundTheory_Automorphic_Parabolic_diagPow_mem_cellLeviParabolic
import Theorems.hex_5c.hex_9c.Thm_GroundTheory_Automorphic_Parabolic_prod_patIdx
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_f7.hex_95.Thm_GroundTheory_Automorphic_Parabolic_isClosed_cellUnipotent
import Theorems.hex_8b.hex_60.Thm_GroundTheory_Automorphic_Parabolic_isClosed_unipotentRadical
import Theorems.hex_0b.hex_9d.Thm_GroundTheory_Automorphic_Parabolic_relVol_self
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero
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
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
variable (β γ w)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (ν : Fin n → ℤ) :
    cellChar F β γ w (diagPow F n ν) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => γ p.1 < γ p.2 ∧ β (w p.2) < β (w p.1)),
        (Measures.modulus (GLnLocal.uniformizer F : F) : ℝ) ^ (ν p.1 - ν p.2) := by
  classical
  set m : ℝ := (Measures.modulus (GLnLocal.uniformizer F : F) : ℝ)
  have hm : m ≠ 0 := NNReal.coe_ne_zero.2 (Measures.modulus_ne_zero (Cartan.uniformizer_ne_zero F))
  have ht := diagPow_mem_cellLeviParabolic (F := F) (β := β) (γ := γ) (w := w) ν
  have htinv := (cellLeviParabolic F β γ w).inv_mem ht
  have hinj : Function.Injective (MulAut.conj (diagPow F n ν)⁻¹).toMonoidHom :=
    (MulAut.conj _).injective

  have hN := relVol_map_conj_diagPow (F := F) (T := fun i j => γ i < γ j) (γ := γ)
    (fun i j h => h) (fun i j k h h' => h.trans h') isPatternGroup_unipotentRadical
    isClosed_unipotentRadical ν
  have hA := relVol_map_conj_diagPow (F := F) (T := fun i j => γ i < γ j ∧ ¬ β (w j) < β (w i))
    (γ := γ) (fun i j h => h.1)
    (fun i j k h h' => ⟨h.1.trans h'.1, fun hc => by
      have := not_lt.1 h.2
      have := not_lt.1 h'.2
      omega⟩)
    isPatternGroup_cellUnipotent isClosed_cellUnipotent ν
  rw [← unipotentCompactG_zero] at hN
  rw [← unipotentCompactG_zero_inf_cellUnipotent (β := β) (w := w)] at hA
  have hmapA : ((unipotentCompactG (F := F) γ 0).map (MulAut.conj (diagPow F n ν)⁻¹).toMonoidHom) ⊓
      cellUnipotent F β γ w = (unipotentCompactG (F := F) γ 0 ⊓ cellUnipotent F β γ w).map
        (MulAut.conj (diagPow F n ν)⁻¹).toMonoidHom := by
    rw [Subgroup.map_inf_eq _ _ _ hinj, map_conj_cellUnipotent htinv]
  have h0 : cellNorm F β γ w (unipotentCompactG γ 0) = 1 := by
    rw [cellNorm, relVol_self, relVol_self, div_one]
  rw [cellChar, h0, cellNorm, hmapA, hN, hA]
  rw [prod_patIdx (P := fun i j => γ i < γ j) (fun p => m ^ (ν p.2 - ν p.1)),
    prod_patIdx (P := fun i j => γ i < γ j ∧ ¬ β (w j) < β (w i)) (fun p => m ^ (ν p.2 - ν p.1))]
  rw [← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter fun p : Fin n × Fin n => γ p.1 < γ p.2) (fun p => ¬ β (w p.2) < β (w p.1)),
    Finset.filter_filter, Finset.filter_filter]
  simp only [not_not]
  have hpos : ∀ s : Finset (Fin n × Fin n), ∏ p ∈ s, m ^ (ν p.2 - ν p.1) ≠ 0 :=
    fun s => Finset.prod_ne_zero_iff.2 fun p _ => zpow_ne_zero _ hm
  rw [mul_div_cancel_left₀ _ (hpos _), one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← _root_.zpow_neg, neg_sub]
end GroundTheory.Automorphic.Parabolic
