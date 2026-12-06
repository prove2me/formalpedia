-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.absCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:46:55.159144+00:00
-- url     : https://prove2.me/submissions/93f48ea4-3943-4701-b54a-f2d8192a9a6d

import Definitions.hex_55.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AbsInvOf
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_54.hex_98.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiAZero
import Theorems.hex_6c.hex_9a.Thm_CrystallineSemistableComparison_B_uJ_th
import Theorems.hex_e8.hex_27.Thm_CrystallineSemistableComparison_PAlg_dpP_phi
import Theorems.hex_33.hex_80.Thm_CrystallineSemistableComparison_Pb_Mid_phiA_succ
import Theorems.hex_b2.hex_31.Thm_CrystallineSemistableComparison_cr_pull_eq
import Theorems.hex_ab.hex_ea.Thm_CrystallineSemistableComparison_pull_pull
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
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
import Theorems.hex_7a.hex_48.Thm_GroundTheory_PAdicHodge_ACris_phi_algebraMap
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_59.hex_a1.Thm_GroundTheory_PAdicHodge_WittVector_frobeniusEquiv_coeff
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
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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


section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
namespace UpperTheory.Ru.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
private theorem phK_dp (A : PAlg l) (n k : ℕ) : IsDPMorphism (A.pdPFil n) (A.pdPFil n) (phK A n k) := by
  induction k with
  | zero => exact ⟨by rw [phK, pow_zero]; exact (Ideal.map_id _).le, fun _ _ => rfl⟩
  | succ k ih =>
    have e : phK A n (k + 1) = (A.phi n).comp (phK A n k) := RingHom.ext (phK_succ A n k)
    rw [e]
    exact IsDPMorphism.comp _ (A.dpP_phi n) ih
private theorem phK_mk (A : PAlg l) (n k : ℕ) (x : A.Acr n) :
    Ideal.Quotient.mk (A.PFil n) (phK A n k x) = Ideal.Quotient.mk (A.PFil n) x ^ l ^ k := by
  induction k with
  | zero => rw [phK_zero, pow_zero, pow_one]
  | succ k ih => rw [phK_succ, B.phi_mk, ih, pow_succ, pow_mul]
private theorem phiA_fix (r : Res l K) (f : ℕ) (hf : ∀ x : r.k, x ^ l ^ f = x) (w : WittVector l r.k) : Pb.Mid.phiA l f (r.w w) = r.w w := by
  have key : ∀ (k : ℕ) (x : Ainf l), ∃ y : Ainf l, Pb.Mid.phiA l k (algebraMap (Ainf l) (Acris l) x) = algebraMap (Ainf l) (Acris l) y ∧
      ∀ i, y.coeff i = x.coeff i ^ l ^ k := by
    intro k x
    induction k with
    | zero => exact ⟨x, rfl, fun i => by simp⟩
    | succ k ih =>
      obtain ⟨y, h1, h2⟩ := ih
      refine ⟨WittVector.frobeniusEquiv l (Ob l) y, ?_, fun i => ?_⟩
      · rw [Pb.Mid.phiA_succ, h1, ACris.phi_algebraMap]
      · rw [WittVector.frobeniusEquiv_coeff, h2, pow_succ, pow_mul]
  obtain ⟨y, h1, h2⟩ := key f (WittVector.map r.s w)
  have e : y = WittVector.map r.s w := by
    ext i
    rw [h2, WittVector.map_coeff, ← map_pow, hf]
  change Pb.Mid.phiA l f (algebraMap (Ainf l) (Acris l) (WittVector.map r.s w)) = algebraMap (Ainf l) (Acris l) (WittVector.map r.s w)
  rw [h1, e]
variable (r : Res l K) (M : Model l K) (n : ℕ)
private theorem gK_succ (k : ℕ) (σ : WittVector l r.k →+* Acris l) (h : ∀ w, Pb.Mid.phiA l k (r.w w) = σ w) (j : ℕ)
    (y : CH.H (Wc.OM l (B.schFn M.p) r.ρ n) j) :
    phiH (PQ M.p (gRes r)) n j ((gK r M n k σ h).pull j y) =
      (gK r M n (k + 1) ((ACris.phi ℂ_[l] l).comp σ) fun w => by
        rw [Pb.Mid.phiA_succ, h]; rfl).pull j y := by
  haveI : RingHomCompTriple σ (ACris.phi ℂ_[l] l) ((ACris.phi ℂ_[l] l).comp σ) := ⟨rfl⟩
  change (phiMor (PQ M.p (gRes r)) n).pull j ((gK r M n k σ h).pull j y) = _
  refine (pull_pull ((ACris.phi ℂ_[l] l).comp σ) (gK r M n k σ h) (phiMor (PQ M.p (gRes r)) n) j y).trans ?_
  exact cr_pull_eq ((gK r M n k σ h).comp (σ'' := (ACris.phi ℂ_[l] l).comp σ) (phiMor (PQ M.p (gRes r)) n))
    (gK r M n (k + 1) ((ACris.phi ℂ_[l] l).comp σ) fun w => by rw [Pb.Mid.phiA_succ, h]; rfl) (fun T => 𝟙 (gObj r M n T)) (fun _ _ => rfl)
    (fun (T : El (PQ M.p (gRes r))) x => phK_succ T.1.obj n k x) j y
private theorem gK_iter (k : ℕ) (σ : WittVector l r.k →+* Acris l) (h : ∀ w, Pb.Mid.phiA l k (r.w w) = σ w) (j : ℕ)
    (y : CH.H (Wc.OM l (B.schFn M.p) r.ρ n) j) :
    (phiH (PQ M.p (gRes r)) n j)^[k] ((gK r M n 0 r.w (phiA_zero' r)).pull j y) = (gK r M n k σ h).pull j y := by
  induction k generalizing σ with
  | zero =>
    have e : σ = r.w := RingHom.ext fun w => (h w).symm.trans (phiA_zero _)
    subst e
    exact congrFun (Function.iterate_zero _) _
  | succ k ih =>
    have e : σ = (ACris.phi ℂ_[l] l).comp ((Pb.Mid.phiA l k).comp r.w) := RingHom.ext fun w => by
      rw [← h, Pb.Mid.phiA_succ]; rfl
    subst e
    have h' : ∀ w, Pb.Mid.phiA l k (r.w w) = ((Pb.Mid.phiA l k).comp r.w) w := fun w => (RingHom.comp_apply _ _ _).symm
    have i1 := ih _ h'
    exact (Function.iterate_succ_apply' _ _ _).trans ((congrArg _ i1).trans (gK_succ r M n k _ h' j y))
private theorem map_sq' (P : CommRingCat.{0} ⥤ Type) {R S S' T : CommRingCat.{0}} {a : R ⟶ S} {b : S ⟶ T} {c : R ⟶ S'} {d : S' ⟶ T}
    (h : a ≫ b = c ≫ d) (y : P.obj R) : P.map b (P.map a y) = P.map d (P.map c y) :=
  (Functor.map_comp_apply P a b y).symm.trans ((congrArg (fun g => P.map g y) h).trans (Functor.map_comp_apply P c d y))
private theorem psi_th (A : PAlg l) (N : ℕ) (x : A.W) : psi A N (A.th x) = Ideal.Quotient.mk _ (x.coeff 0) ^ l ^ N :=
  Pb.Mid.frbN_apply _ N _
private theorem qq_psi (A : PAlg l) (n N : ℕ) :
    (CommRingCat.ofHom (B.uJ true A n)) ≫ CommRingCat.ofHom (Pb.Mid.frbN (l_pq A n) N) =
      CommRingCat.ofHom (psi A N) ≫ CommRingCat.ofHom (qq A n) := by
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  refine congrArg CommRingCat.ofHom (RingHom.ext fun x => ?_)
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Pb.Mid.frbN (l_pq A n) N (B.uJ true A n (A.th w)) = qq A n (psi A N (A.th w))
  rw [Pb.Mid.frbN_apply, psi_th, map_pow, qq_mk, B.uJ_th]
  rfl
private theorem qq_frob (A : PAlg l) (n f : ℕ) (h) :
    CommRingCat.ofHom (qq A n) ≫ CommRingCat.ofHom (Ideal.quotientMap (A.PFil n) (phK A n f) h) =
      CommRingCat.ofHom (Pb.Mid.frbN (l_qb A) f) ≫ CommRingCat.ofHom (qq A n) := by
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  refine congrArg CommRingCat.ofHom (RingHom.ext fun q => ?_)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (qq A n q)
  rw [RingHom.comp_apply, RingHom.comp_apply, Pb.Mid.frbN_apply, map_pow, ← hz, Ideal.quotientMap_mk, phK_mk]
private theorem phK_iA (A : PAlg l) (f : ℕ) (hf : ∀ x : r.k, x ^ l ^ f = x) (w : Wc.Wm l r.k n) : phK A n f (iA r A n w) = iA r A n w := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [iA_mk, phK_cris, phiA_fix r f hf]
private theorem absCl_fr (f : ℕ) (hf : ∀ x : r.k, x ^ l ^ f = x) (F : PQ M.p (gRes r) ⟶ PQ M.p (gRes r)) (hF : IsFr f F) (j : ℕ)
    (y : CH.H (Wc.OM l (B.schFn M.p) r.ρ n) j) :
    (phiH _ n j)^[f] ((gK r M n 0 r.w (phiA_zero' r)).pull j y) = pullH F n j ((gK r M n 0 r.w (phiA_zero' r)).pull j y) := by
  refine (gK_iter r M n f r.w (phiA_fix r f hf) j y).trans ?_
  refine Eq.trans ?_ (pull_pull r.w (gK r M n 0 r.w (phiA_zero' r)) (pullMor F n) j y).symm
  exact cr_pull_eq (gK r M n f r.w (phiA_fix r f hf)) ((gK r M n 0 r.w (phiA_zero' r)).comp (σ'' := r.w) (pullMor F n))
    (fun T => crHom (T := gObj r M n T) (T' := gObj r M n ((elMap F).obj T)) (phK T.1.obj n f) (phK_iA r n T.1.obj f hf)
      (phK_dp T.1.obj n f) fun h => by
        have hy := hF T.1.obj (Pb.Mid.frbN (l_qb T.1.obj) f) (Pb.Mid.frbN_apply _ f) T.2
        change (B.schFn M.p).Pt.map (CommRingCat.ofHom (Ideal.quotientMap _ (phK T.1.obj n f) h))
          ((B.schFn M.p).Pt.map (CommRingCat.ofHom (qq T.1.obj n)) T.2.1) =
            (B.schFn M.p).Pt.map (CommRingCat.ofHom (qq T.1.obj n)) (F.app T.1.obj T.2).1
        rw [hy]
        exact map_sq' (B.schFn M.p).Pt (qq_frob T.1.obj n f h) T.2.1)
    (fun {T T'} g x => (phK_nat g.1.hom n f x).symm)
    (fun (T : El (PQ M.p (gRes r))) x => phK_zero T.1.obj n _) j y
private theorem absCl_rd (N : ℕ) (ρ : M.P ⟶ PQ M.p (gRes r)) (hρ : IsRd N ρ) (m : MuMor r M n) (hm : IsMu r M n N m) (j : ℕ)
    (y : CH.H (Wc.OM l (B.schFn M.p) r.ρ n) j) :
    betaM M n j (m.pull j y) = pullH ρ n j ((gK r M n 0 r.w (phiA_zero' r)).pull j y) := by
  obtain ⟨η, h1, h2, -, h3, h4⟩ := hm
  refine (pull_pull r.w m (B.βMor (B.schFn M.p) (okToOC l K) true n) j y).trans
    (Eq.trans ?_ (pull_pull r.w (gK r M n 0 r.w (phiA_zero' r)) (pullMor ρ n) j y).symm)
  exact cr_pull_eq (m.comp (σ'' := r.w) (B.βMor (B.schFn M.p) (okToOC l K) true n))
    ((gK r M n 0 r.w (phiA_zero' r)).comp (σ'' := r.w) (pullMor ρ n))
    (fun T => crHom (T := m.G.obj ((B.gT (B.schFn M.p) (okToOC l K) true n).obj T)) (T' := gObj r M n ((elMap ρ).obj T))
      (η _).toRingHom (fun w => h3 _ w) (h2 _) fun h => by
        have hy := hρ T.1.obj (psi T.1.obj N) (psi_th _ N) T.2
        refine (h4 ((B.gT (B.schFn M.p) (okToOC l K) true n).obj T) h (Pb.Mid.frbN (l_pq T.1.obj n) N) (Pb.Mid.frbN_apply _ N)).trans ?_
        change (B.schFn M.p).Pt.map (CommRingCat.ofHom (Pb.Mid.frbN (l_pq T.1.obj n) N))
          ((B.schFn M.p).Pt.map (CommRingCat.ofHom (B.uJ true T.1.obj n)) T.2.1) =
            (B.schFn M.p).Pt.map (CommRingCat.ofHom (qq T.1.obj n)) (ρ.app T.1.obj T.2).1
        rw [hy]
        exact map_sq' (B.schFn M.p).Pt (qq_psi T.1.obj n N) T.2.1)
    (fun {T T'} g x => by
      have e := m.nat ((B.gT (B.schFn M.p) (okToOC l K) true n).map g) x
      exact (h1 _ _).symm.trans (e.trans (congrArg (mapAcr g.1.hom n) (h1 _ x))))
    (fun (T : El M.P) x => (phK_zero T.1.obj n _).trans (h1 _ x).symm) j y
end UpperTheory.Ru.crystallineComparison
end
end

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (r : Res l K) (M : Model l K) (n : ℕ)
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution : AbsCl := by
  intro l _ K r M f N n j hf F ρ hF hρ m hm y
  exact ⟨(gK r M n 0 r.w (phiA_zero' r)).pull j y, absCl_fr r M n f hf F hF j y, absCl_rd r M n N ρ hρ m hm j y⟩
end UpperTheory.Ru.crystallineComparison
