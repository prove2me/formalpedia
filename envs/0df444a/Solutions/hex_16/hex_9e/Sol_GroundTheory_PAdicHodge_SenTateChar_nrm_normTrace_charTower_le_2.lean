-- Prove2me | solution 2 for GroundTheory.PAdicHodge.SenTateChar.nrm_normTrace_charTower_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:24:22.769525+00:00
-- url     : https://prove2.me/submissions/ea1dc94e-8cc6-4b60-883f-cb493dcbdd60

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
import Theorems.hex_6d.hex_77.Thm_GroundTheory_PAdicHodge_SenTateChar_baseUnifNrm_le_one
import Theorems.hex_73.hex_69.Thm_GroundTheory_PAdicHodge_SenTateChar_nrm_normTrace_step_le
import Theorems.hex_f6.hex_c0.Thm_GroundTheory_PAdicHodge_SenTateChar_sum_zpow_neg_le
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_07.hex_05.Thm_GroundTheory_PAdicHodge_SenTateChar_charTower_mono
import Theorems.hex_98.hex_56.Thm_GroundTheory_PAdicHodge_SenTateChar_finiteDimensional_charTower
import Theorems.hex_9d.hex_1c.Thm_GroundTheory_PAdicHodge_baseUnifNrm_pos
import Theorems.hex_8d.hex_29.Thm_GroundTheory_PAdicHodge_normTrace_mem
import Theorems.hex_91.hex_26.Thm_GroundTheory_PAdicHodge_normTrace_normTrace_of_le
import Theorems.hex_6b.hex_93.Thm_GroundTheory_PAdicHodge_normTrace_of_mem
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_89.hex_44.Thm_GroundTheory_PAdicHodge_nrm_nonneg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hη : Continuous η) (hA : ∀ n, artinImage K η n ≠ ⊥)
    {n' n₀ : ℕ} (hn' : n' ≤ n₀) (h2 : 2 ≤ artinLevel K η n')
    (hper : ∀ n, n₀ ≤ n →
      artinLevel K η (n + absRamificationIndex K) = artinLevel K η n + 1)
    {τ : Gal(PadicAlgCl p/K)} {b : ℕ} (hb2 : 2 ≤ b) (hτb : η τ ∈ unitsOneAdd p b)
    (hτb' : η τ ∉ unitsOneAdd p (b + 1)) {n : ℕ} (hnb : b ≤ n) (hn : artinLevel K η n₀ ≤ n)
    {m : ℕ} {y : PadicAlgCl p} (hy : y ∈ charTower η m) :
    nrm K (normTrace (charTower η n) y) ≤
      baseUnifNrm K (PadicAlgCl p) ^ (-(2 * absRamificationIndex K : ℝ)) * nrm K y := by
  have hfin : ∀ k, FiniteDimensional K (charTower η k) := fun k => finiteDimensional_charTower hη k
  have hϖ0 : 0 < baseUnifNrm K (PadicAlgCl p) := baseUnifNrm_pos
  have hϖ1 : baseUnifNrm K (PadicAlgCl p) ≤ 1 := baseUnifNrm_le_one
  have hone : 1 ≤ baseUnifNrm K (PadicAlgCl p) ^ (-(2 * absRamificationIndex K : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hϖ0 hϖ1 (by
      have : (0 : ℝ) ≤ 2 * absRamificationIndex K := by positivity
      linarith)
  rcases le_total m n with hmn | hnm
  · rw [normTrace_of_mem _ (charTower_mono η hmn hy)]
    exact le_mul_of_one_le_left (nrm_nonneg _) hone
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm

  have hclaim : ∀ j, ∀ z ∈ charTower η (n + j), nrm K (normTrace (charTower η n) z) ≤
      baseUnifNrm K (PadicAlgCl p) ^ (-(∑ i ∈ Finset.range j, (absRamificationIndex K : ℝ) *
        (p : ℝ) ^ (-((n + i - artinLevel K η n₀ : ℕ) : ℤ)))) * nrm K z := by
    intro j
    induction j with
    | zero =>
      intro z hz
      rw [add_zero] at hz
      rw [normTrace_of_mem _ hz]
      simp
    | succ j ih =>
      intro z hz
      have hz' : normTrace (charTower η (n + j)) z ∈ charTower η (n + j) := normTrace_mem _ z
      have hcomp : normTrace (charTower η n) (normTrace (charTower η (n + j)) z) =
          normTrace (charTower η n) z :=
        normTrace_normTrace_of_le (charTower_mono η (Nat.le_add_right n j)) z
      have hstep := nrm_normTrace_step_le hη hA hn' h2 hper hb2 hτb hτb'
        (show b ≤ n + j by omega) (show artinLevel K η n₀ ≤ n + j by omega)
        (show z ∈ charTower η (n + j + 1) by simpa [add_assoc] using hz)
      rw [← hcomp]
      refine (ih _ hz').trans ?_
      rw [Finset.sum_range_succ, neg_add, Real.rpow_add hϖ0, mul_assoc]
      exact mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hϖ0.le _)
  refine (hclaim j y hy).trans (mul_le_mul_of_nonneg_right ?_ (nrm_nonneg _))
  refine Real.rpow_le_rpow_of_exponent_ge hϖ0 hϖ1 (neg_le_neg ?_)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  calc ∑ i ∈ Finset.range j, (absRamificationIndex K : ℝ) *
        (p : ℝ) ^ (-((n + i - artinLevel K η n₀ : ℕ) : ℤ))
      ≤ ∑ i ∈ Finset.range j, (absRamificationIndex K : ℝ) * (p : ℝ) ^ (-(i : ℤ)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact zpow_le_zpow_right₀ hp1 (by omega)
    _ = (absRamificationIndex K : ℝ) * ∑ i ∈ Finset.range j, (p : ℝ) ^ (-(i : ℤ)) := by
        rw [Finset.mul_sum]
    _ ≤ (absRamificationIndex K : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_left ((sum_zpow_neg_le j).trans ?_) (Nat.cast_nonneg _)
        have : 0 ≤ (p : ℝ) ^ (-(j : ℤ)) := by positivity
        linarith
    _ = 2 * absRamificationIndex K := by ring
end GroundTheory.PAdicHodge.SenTateChar
