-- Prove2me | Definitions.hex_d4.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FmapOf
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FmapOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:42.549759+00:00
-- url     : https://prove2.me/theorems/d4e34c12-8d3b-5355-8802-f4697d79b8e5
-- title:
--   Fmap Of
-- statement:
--   Definitions and structural lemmas for Fmap Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FmapOf.lean

import Mathlib
import Definitions.hex_7f.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PhiTTmul
import Definitions.hex_0d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TLTensor
import Theorems.hex_99.hex_c9.Thm_CrystallineSemistableComparison_Pb_Psi_E_fix
import Theorems.hex_e0.hex_a9.Thm_CrystallineSemistableComparison_Pb_Psi_T_fac
import Theorems.hex_5c.hex_70.Thm_CrystallineSemistableComparison_Pb_Psi_T_gal
import Theorems.hex_cf.hex_54.Thm_CrystallineSemistableComparison_Pb_Psi_T_ksmul
import Theorems.hex_36.hex_03.Thm_CrystallineSemistableComparison_Pb_Psi_T_lTensor
import Theorems.hex_74.hex_e7.Thm_CrystallineSemistableComparison_Pb_Psi_T_phi
import Theorems.hex_fd.hex_ca.Thm_CrystallineSemistableComparison_Pb_Psi_T_smul
import Theorems.hex_80.hex_4d.Thm_CrystallineSemistableComparison_fac
import Theorems.hex_ce.hex_93.Thm_GlobalTheory_CompanionTheory_FrobFac_T_fac
import Theorems.hex_bb.hex_d8.Thm_GlobalTheory_CompanionTheory_FrobPairing_T_gal
import Theorems.hex_9e.hex_15.Thm_GlobalTheory_CompanionTheory_FrobPairing_T_smul
import Theorems.hex_f1.hex_5b.Thm_GlobalTheory_CompanionTheory_FrobPsi_T_ksmul
import Theorems.hex_85.hex_69.Thm_GlobalTheory_CompanionTheory_FrobPsi_T_lTensor
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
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
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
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
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def cA (r : Res l K) {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) : AW r →+* C₀ := c
theorem hkA (r : Res l K) {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) :
    ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = cA r c (algebraMap (WittVector l r.k) (AW r) w) := hk
def vinv {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (hl : IsUnit (c l)) : C₀ := ↑(hl.unit⁻¹)
theorem vinv_mul {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (hl : IsUnit (c l)) : vinv c hl * c l = 1 := hl.val_inv_mul
theorem map_vinv {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (hl : IsUnit (c l)) (g : C₀ →+* C₀) (hg : g (c l) = c l) :
    g (vinv c hl) = vinv c hl := by
  have h1 : c l * g (vinv c hl) = 1 := by rw [← hg, ← map_mul, mul_comm, vinv_mul, map_one]
  calc g (vinv c hl) = (vinv c hl * c l) * g (vinv c hl) := by rw [vinv_mul, one_mul]
    _ = vinv c hl := by rw [mul_assoc, h1, mul_one]
def psiF (r : Res l K) {N : ℕ} (F : Fac r N) {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) (hl : IsUnit (c l)) (M : Model l K) (j : ℕ) :
    HL M j →+ (Module.Dual (Wc.K₀ l r.k) (Wc.D l (B.schFn M.p) r.ρ j) →+ C₀) :=
  Psi.psi (cA r c) k (hkA r c k hk) (vinv c hl ^ F.e M j) (F.α M j)
theorem psiF_apply (r : Res l K) {N : ℕ} (F : Fac r N) {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) (hl : IsUnit (c l)) (M : Model l K) (j : ℕ)
    (x : HL M j) (f : Module.Dual (Wc.K₀ l r.k) (Wc.D l (B.schFn M.p) r.ρ j)) :
    psiF r F c k hk hl M j x f = vinv c hl ^ F.e M j * Psi.T (cA r c) k (hkA r c k hk) f (F.α M j x) := rfl
theorem alg_cancel {R : Type} [CommRing R] {v L X Y : R} (h : v * L = 1) (m a b : ℕ)
    (e : L ^ m * (L ^ a * X - L ^ b * Y) = 0) : v ^ b * X = v ^ a * Y := by
  have hv : ∀ n, v ^ n * L ^ n = 1 := fun n => by rw [← mul_pow, h, one_pow]
  have e1 : L ^ a * X = L ^ b * Y := by
    have := congrArg (v ^ m * ·) e
    simp only [mul_zero] at this
    rw [← mul_assoc, hv, one_mul] at this
    exact sub_eq_zero.1 this
  calc v ^ b * X = v ^ b * ((v ^ a * L ^ a) * X) := by rw [hv, one_mul]
    _ = v ^ a * v ^ b * (L ^ a * X) := by ring
    _ = v ^ a * v ^ b * (L ^ b * Y) := by rw [e1]
    _ = v ^ a * ((v ^ b * L ^ b) * Y) := by ring
    _ = v ^ a * Y := by rw [hv, one_mul]
theorem psiF_lin (r : Res l K) {N : ℕ} (F : Fac r N) {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) (hl : IsUnit (c l)) (M : Model l K) (hM : M.Sm) (j : ℕ) (a : (per l K).A) (x : HL M j)
    (f : Module.Dual (Wc.K₀ l r.k) (Wc.D l (B.schFn M.p) r.ρ j)) :
    psiF r F c k hk hl M j (a • x) f = c ((per l K).φ^[N] a) * psiF r F c k hk hl M j x f := by
  rw [psiF_apply, psiF_apply, F.lin M hM j a x]
  have e : ((per l K).φ^[N] a • F.α M j x : AL r M j) = ((show AW r from (per l K).φ^[N] a) • F.α M j x) := rfl
  rw [e, Psi.T_smul, show cA r c ((⇑(per l K).φ)^[N] a) = c ((⇑(per l K).φ)^[N] a) from rfl]
  ring
theorem psiF_lin' (r : Res l K) {N : ℕ} (F : Fac r N) {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) (hl : IsUnit (c l)) (M : Model l K) (j : ℕ) (z : Wc.K₀ l r.k) (x : HL M j)
    (f : Module.Dual (Wc.K₀ l r.k) (Wc.D l (B.schFn M.p) r.ρ j)) :
    psiF r F c k hk hl M j x (z • f) = k z * psiF r F c k hk hl M j x f := by
  rw [psiF_apply, psiF_apply]
  rw [show Psi.T (cA r c) k (hkA r c k hk) (z • f) (F.α M j x) = k z * Psi.T (cA r c) k (hkA r c k hk) f (F.α M j x) from
    Psi.T_ksmul (cA r c) k (hkA r c k hk) z f (F.α M j x)]
  ring
theorem psiF_act (r : Res l K) {N : ℕ} (F : Fac r N) {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) (hl : IsUnit (c l)) (σC : K.fixingSubgroup → C₀ →+* C₀)
    (hσc : ∀ g a, σC g (c a) = c ((per l K).σA g a)) (hσk : ∀ g x, σC g (k x) = k x)
    (M : Model l K) (hM : M.Sm) (j : ℕ) (g : K.fixingSubgroup) (x : HL M j)
    (f : Module.Dual (Wc.K₀ l r.k) (Wc.D l (B.schFn M.p) r.ρ j)) :
    psiF r F c k hk hl M j (galL M j g x) f = σC g (psiF r F c k hk hl M j x f) := by
  rw [psiF_apply, psiF_apply, F.gal M hM j g x,
    Psi.T_gal (cA r c) k (hkA r c k hk) ((per l K).σA g : AW r →+* AW r) (σC g) (F.galT M j g)
      (fun a y => F.galT_tmul M hM j g a y) (fun a => hσc g a) (hσk g),
    map_mul, map_pow, map_vinv c hl (σC g) (by rw [hσc, map_natCast])]
theorem psiF_phi (r : Res l K) {N : ℕ} (F : Fac r N) {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) (hl : IsUnit (c l)) (φC : C₀ →+* C₀) (hφc : ∀ a, φC (c a) = c ((per l K).φ a))
    (hφk : ∀ x, φC (k x) = k (Wc.frob₀ l r.k x))
    (M : Model l K) (hM : M.Sm) (j : ℕ) {m : ℕ} (b : Module.Basis (Fin m) (Wc.K₀ l r.k) (Wc.D l (B.schFn M.p) r.ρ j))
    (x : HL M j) (f : Module.Dual (Wc.K₀ l r.k) (Wc.D l (B.schFn M.p) r.ρ j)) :
    psiF r F c k hk hl M j (phiL M j x) f =
      ∑ s, φC (psiF r F c k hk hl M j x (b.coord s)) * k (f (Wc.phiD l (B.schFn M.p) r.ρ j (b s))) := by
  rw [psiF_apply, F.phi M hM j x,
    Psi.T_phi (cA r c) k (hkA r c k hk) ((per l K).φ : AW r →+* AW r) φC (Wc.phiS l (B.schFn M.p) r.ρ j).lim
      (WittVector.FractionRing.frobeniusRingHom l r.k) (Wc.phiD l (B.schFn M.p) r.ρ j)
      (fun x y => TensorProduct.map_tmul _ _ x y) (F.phiT M j) (fun a y => F.phiT_tmul M hM j a y) hφc hφk b f,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [psiF_apply, map_mul, map_pow, map_vinv c hl φC (by rw [hφc, map_natCast])]
  exact (mul_assoc _ _ _).symm
theorem psiF_nat (r : Res l K) {N : ℕ} (F : Fac r N) {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) (hl : IsUnit (c l)) (M M' : Model l K) (u : M.X ⟶ M'.X) (hu : u ≫ M'.p = M.p) (hM : M.Sm) (hM' : M'.Sm) (j : ℕ)
    (x : HL M' j) (f : Module.Dual (Wc.K₀ l r.k) (Wc.D l (B.schFn M.p) r.ρ j)) :
    psiF r F c k hk hl M j (pullL u hu j x) f = psiF r F c k hk hl M' j x (f ∘ₗ r.iso.pull u hu j) := by
  obtain ⟨m, hm⟩ := F.nat M M' u hu hM hM' j x
  have h0 := congrArg (Psi.T (cA r c) k (hkA r c k hk) f) hm
  rw [map_zero] at h0
  have e1 : ∀ (a : (per l K).A) (z : AL r M j), (a • z : AL r M j) = ((show AW r from a) • z) := fun _ _ => rfl
  rw [e1, Psi.T_smul, map_sub, e1, e1, Psi.T_smul, Psi.T_smul, Psi.T_lTensor] at h0
  have hc : ∀ n : ℕ, cA r c (show AW r from ((l : (per l K).A) ^ n)) = c l ^ n := fun n => by
    change c ((l : Acris l) ^ n) = _
    rw [map_pow]
  rw [hc, hc, hc] at h0
  rw [psiF_apply, psiF_apply]
  exact alg_cancel (vinv_mul c hl) m (F.e M' j) (F.e M j) h0
def hF (r : Res l K) {N : ℕ} (F : Fac r N) (M : Model l K) (j : ℕ) (f : HL M j →+ (per l K).B) : LW r M j →+ (per l K).B where
  toFun y := f (F.β M j ((1 : AW r) ⊗ₜ y))
  map_zero' := by rw [tmul_zero, map_zero, map_zero]
  map_add' y y' := by rw [tmul_add, map_add, map_add]
theorem one_tmul_smul (r : Res l K) (M : Model l K) (j : ℕ) (w : WittVector l r.k) (y : LW r M j) :
    ((1 : AW r) ⊗ₜ[WittVector l r.k] (w • y) : AL r M j) = ((show (per l K).A from r.w w) • ((1 : AW r) ⊗ₜ[WittVector l r.k] y) : AL r M j) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  rfl
theorem tmul_eq_smul (r : Res l K) (M : Model l K) (j : ℕ) (a : AW r) (y : LW r M j) :
    (a ⊗ₜ[WittVector l r.k] y : AL r M j) = ((show (per l K).A from a) • ((1 : AW r) ⊗ₜ[WittVector l r.k] y) : AL r M j) := by
  rw [TensorProduct.smul_tmul']
  exact congrArg (· ⊗ₜ[WittVector l r.k] y) (mul_one (show Acris l from a)).symm
theorem inv_aux {R : Type} [CommRing R] {v L X Y : R} (hv : v * L = 1) (e : ℕ) (h1 : Y = L ^ e * X) : X = v ^ e * Y := by
  rw [h1, ← mul_assoc, ← mul_pow, hv, one_pow, one_mul]
set_option maxHeartbeats 4000000 in
theorem psiF_fac (r : Res l K) {N : ℕ} (F : Fac r N) {C₀ : Type} [CommRing C₀] (c : Acris l →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) (hl : IsUnit (c l)) (ι : C₀ →+* (per l K).B) (hιc : ∀ a, ι (c a) = (per l K).i a) (hR : (per l K).Facts)
    (hσw : ∀ g w, (per l K).σA g (r.w w) = r.w w) (M : Model l K) (hM : M.Sm) (j : ℕ) {m : ℕ}
    (b : Module.Basis (Fin m) (Wc.K₀ l r.k) (Wc.D l (B.schFn M.p) r.ρ j)) :
    ∃ w : Fin m → (HL M j →+ (per l K).B) → (per l K).B,
      (∀ f, GMod.Fn (per l K) (M.HA true).toGMod j f → ∀ s (σ : K.fixingSubgroup), (per l K).σ σ (w s f) = w s f) ∧
      ∀ x f, GMod.Fn (per l K) (M.HA true).toGMod j f →
        f ((phiL M j)^[N] x) = ∑ s, ι (psiF r F c k hk hl M j x (b.coord s)) * w s f := by
  classical
  have hh : ∀ f, GMod.Fn (per l K) (M.HA true).toGMod j f → ∀ (w : WittVector l r.k) (y : LW r M j),
      hF r F M j f (w • y) = ((per l K).i : AW r →+* (per l K).B) (algebraMap (WittVector l r.k) (AW r) w) * hF r F M j f y := by
    intro f hf w y
    change f (F.β M j ((1 : AW r) ⊗ₜ (w • y))) = _ * f (F.β M j ((1 : AW r) ⊗ₜ y))
    rw [one_tmul_smul, LinearMap.map_smul, hf.1]
    rfl
  have hE : ∀ f (hf : GMod.Fn (per l K) (M.HA true).toGMod j f), ∃ E : Wc.K₀ l r.k ⊗[WittVector l r.k] LW r M j →+ (per l K).B,
      (∀ x y, E (x ⊗ₜ y) = ι (k x) * hF r F M j f y) ∧
      ∀ G : AL r M j →+ (per l K).B, (∀ a y, G (a ⊗ₜ y) = ((per l K).i : AW r →+* (per l K).B) a * hF r F M j f y) →
        ∀ z, G z = ∑ s, ι (Psi.T (cA r c) k (hkA r c k hk) (b.coord s) z) * E (b s) := fun f hf =>
    Psi.T_fac (cA r c) k (hkA r c k hk) ι ((per l K).i : AW r →+* (per l K).B) hιc (hF r F M j f) (hh f hf) b
  refine ⟨fun s f => if hf : GMod.Fn (per l K) (M.HA true).toGMod j f then (hE f hf).choose (b s) else 0, ?_, ?_⟩
  · intro f hf s σ
    dsimp only
    rw [dif_pos hf]
    refine Psi.E_fix k ι ((per l K).σ σ) (hF r F M j f) _ (hE f hf).choose_spec.1 (fun w => ?_) (fun y => ?_) (b s)
    · rw [hk, hιc, ← hR.i_σ, hσw]
    · change (per l K).σ σ (f (F.β M j ((1 : AW r) ⊗ₜ y))) = f (F.β M j ((1 : AW r) ⊗ₜ y))
      rw [← hf.2]
      exact congrArg f (F.galβ M hM j σ y)
  · intro x f hf
    dsimp only
    let G : AL r M j →+ (per l K).B :=
      { toFun := fun z => f (F.β M j z)
        map_zero' := by rw [map_zero, map_zero]
        map_add' := fun z z' => by rw [map_add, map_add] }
    have hG := (hE f hf).choose_spec.2 G (fun a y => by
      change f (F.β M j (a ⊗ₜ y)) = _
      rw [tmul_eq_smul, LinearMap.map_smul, hf.1]
      rfl) (F.α M j x)
    have h1 : f (F.β M j (F.α M j x)) = (per l K).i ((l : (per l K).A) ^ F.e M j) * f ((phiL M j)^[N] x) := by
      rw [F.fac M hM j x, hf.1]
    have hv : ι (vinv c hl) * (per l K).i (l : (per l K).A) = 1 := by
      rw [← hιc, ← map_mul, vinv_mul, map_one]
    have h2 : f ((phiL M j)^[N] x) = ι (vinv c hl) ^ F.e M j * f (F.β M j (F.α M j x)) :=
      inv_aux hv (F.e M j) (h1.trans (congrArg (· * f ((phiL M j)^[N] x)) (map_pow _ _ _)))
    have hG' : f (F.β M j (F.α M j x)) = _ := hG
    rw [h2, hG', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dif_pos hf, psiF_apply, map_mul, map_pow]
    exact (mul_assoc _ _ _).symm
def fmapS (r : Res l K) (Amp : ∀ M : Model l K, E.LineData M.X → Prop) (N : ℕ) (F : Fac r N)
    (C₀ : Type) [CommRing C₀] (c : Acris l →+* C₀) (ι : C₀ →+* (per l K).B) (φ : C₀ →+* C₀)
    (σ : K.fixingSubgroup → C₀ →+* C₀) (q : ℚ_[l] →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hC : (perCOf r C₀ c ι φ σ q k).Facts) (hR : (per l K).Facts)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) (hl : IsUnit (c l))
    (hφk : ∀ x, φ (k x) = k (Wc.frob₀ l r.k x)) (hσk : ∀ g x, σ g (k x) = k x)
    (hσw : ∀ g w, (per l K).σA g (r.w w) = r.w w)
    (hfin : ∀ M : Model l K, M.Sm → ∀ j, Module.Finite (WittVector l r.k) (LW r M j))
    (hid : ∀ M : Model l K, M.Sm → ∀ j (x : r.iso.D M j), r.iso.pull (𝟙 M.X) (Category.id_comp _) j x = x) :
    FMap Model.Sm (perCOf r C₀ c ι φ σ q k) r.iso (dat Amp) (fun {M N u hu a b} _ j =>
      (Model.pullH (M := M) (N := N) u hu true j).lim.toAddMonoidHom) :=
  { k := N
    ψ := fun {M} _ j => psiF r F c k hk hl M j
    fin := fun M hM j => by
      have := hfin M hM j
      exact (inferInstance : Module.Finite (Wc.K₀ l r.k) (Wc.K₀ l r.k ⊗[WittVector l r.k] LW r M j))
    pull_id := hid
    lin := fun {M} _ hM j a x f => psiF_lin r F c k hk hl M hM j a x f
    lin' := fun {M} _ _ j z x f => psiF_lin' r F c k hk hl M j z x f
    act := fun {M} _ hM j g x f => psiF_act r F c k hk hl σ hC.σ_c hσk M hM j g x f
    phi := fun {M} _ hM j _ b x f => psiF_phi r F c k hk hl φ hC.φ_c hφk M hM j b x f
    nat := fun {M M'} {u hu} {_ _} _ hM hM' j x f => psiF_nat r F c k hk hl M M' u hu hM hM' j x f
    fac := fun {M} _ hM j _ b => psiF_fac r F c k hk hl ι hC.ι_c hR hσw M hM j b }
end CrystallineSemistableComparison.Pb


