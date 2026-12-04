-- Prove2me | Definitions.hex_54.hex_98.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiAZero
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiAZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:50:51.409847+00:00
-- url     : https://prove2.me/theorems/5498e36d-8a99-536a-a431-48e7e780715c
-- title:
--   Phi AZero
-- statement:
--   Definitions and structural lemmas for Phi AZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/PhiAZero.lean

import Definitions.hex_55.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AbsInvOf
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Theorems.hex_f4.hex_dc.Thm_CrystallineSemistableComparison_PAlg_isPd_pdPFil
import Theorems.hex_20.hex_89.Thm_CrystallineSemistableComparison_PAlg_mapAcr_phi
import Theorems.hex_05.hex_ca.Thm_CrystallineSemistableComparison_PAlg_mapAcr_toAcr
import Theorems.hex_c7.hex_1d.Thm_CrystallineSemistableComparison_PAlg_phi_cris
import Theorems.hex_33.hex_80.Thm_CrystallineSemistableComparison_Pb_Mid_phiA_succ
import Theorems.hex_0e.hex_26.Thm_CrystallineSemistableComparison_RL_pd_mor
import Theorems.hex_db.hex_2e.Thm_CrystallineSemistableComparison_pdI_l
import Theorems.hex_f5.hex_43.Thm_CrystallineSemistableComparison_witt_unit
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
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


set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
namespace UpperTheory.Ru.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem l_pfil (A : PAlg l) (n : ℕ) : (l : A.Acr n) ∈ A.PFil n :=
  Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
def tq (A : PAlg l) (n : ℕ) : A.W →+* A.Acr n ⧸ A.PFil n := (Ideal.Quotient.mk _).comp (A.toAcr n)
theorem tq_l (A : PAlg l) (n : ℕ) : tq A n (l : A.W) = 0 := by
  rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (A.PFil n))]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (l_pfil A n)
theorem tq_xi (A : PAlg l) (n : ℕ) : tq A n A.xi = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  rw [toAcr_xi]
  exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, le_rfl, rfl⟩)
theorem xi_coeff (A : PAlg l) : A.xi.coeff 0 = - A.s (pFlat l) := by
  have h : (xi0 l).coeff 0 = - pFlat l := by
    rw [← WittVector.constantCoeff_apply, xi0, map_sub, map_natCast, CharP.cast_eq_zero, zero_sub,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  change (WittVector.map A.s (xi0 l)).coeff 0 = _
  rw [WittVector.map_coeff, h, map_neg]
def aq (A : PAlg l) (n : ℕ) : A.A →+* A.Acr n ⧸ A.PFil n :=
  (WittVector.constantCoeff (p := l) (R := A.A)).liftOfSurjective (WittVector.constantCoeff_surjective l)
    ⟨tq A n, fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ((A.mem_span_l_iff x).2 hx)
      rw [RingHom.mem_ker, map_mul, tq_l, mul_zero]⟩
theorem aq_coeff (A : PAlg l) (n : ℕ) (x : A.W) : aq A n (x.coeff 0) = tq A n x :=
  RingHom.liftOfSurjective_comp_apply _ _ _ x
theorem aq_pi (A : PAlg l) (n : ℕ) : aq A n (A.s (pFlat l)) = 0 := by
  have h := aq_coeff A n A.xi
  rw [xi_coeff, map_neg, tq_xi, neg_eq_zero] at h
  exact h
def qq (A : PAlg l) (n : ℕ) : Qb A →+* A.Acr n ⧸ A.PFil n :=
  Ideal.Quotient.lift _ (aq A n) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, aq_pi, mul_zero]
theorem qq_mk (A : PAlg l) (n : ℕ) (x : A.W) :
    qq A n (Ideal.Quotient.mk _ (x.coeff 0)) = Ideal.Quotient.mk _ (A.toAcr n x) := aq_coeff A n x
theorem qq_nat {A A' : PAlg l} (f : A ⟶ A') (n : ℕ) :
    (Ideal.quotientMap (A'.PFil n) (mapAcr f n) (B.jj_le true f n)).comp (qq A n) = (qq A' n).comp (PAlg.mapQ f (pFlat l)) := by
  refine RingHom.ext fun q => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨x, rfl⟩ := WittVector.constantCoeff_surjective l a
  have e : PAlg.mapQ f (pFlat l) (Ideal.Quotient.mk _ (WittVector.constantCoeff x)) = Ideal.Quotient.mk _ ((mapW f x).coeff 0) := by
    change Ideal.Quotient.mk _ (Hom.f f (x.coeff 0)) = _
    rw [mapW, WittVector.map_coeff]
  rw [RingHom.comp_apply, RingHom.comp_apply, e, qq_mk]
  change Ideal.quotientMap _ _ _ (qq A n (Ideal.Quotient.mk _ (x.coeff 0))) = _
  rw [qq_mk, Ideal.quotientMap_mk, mapAcr_toAcr]
def iA (r : Res l K) (A : PAlg l) (n : ℕ) : Wc.Wm l r.k n →+* A.Acr n := (mapAcr A.fromBase n).comp (Pb.Mid.wn r n)
theorem iA_mk (r : Res l K) (A : PAlg l) (n : ℕ) (w : WittVector l r.k) :
    iA r A n (Ideal.Quotient.mk _ w) = A.cris n (r.w w) := mapAcr_cris A.fromBase n (r.w w)
theorem iA_mk' (r : Res l K) (A : PAlg l) (n : ℕ) (w : WittVector l r.k) :
    iA r A n (Ideal.Quotient.mk _ w) = A.toAcr n (A.sW (WittVector.map r.s w)) :=
  (iA_mk r A n w).trans (A.cris_algebraMap n _)
theorem iA_nat (r : Res l K) {A A' : PAlg l} (f : A ⟶ A') (n : ℕ) (w : Wc.Wm l r.k n) :
    mapAcr f n (iA r A n w) = iA r A' n w := B.mapAcr_fromBase f n _
theorem l_pfil0 (A : PAlg l) : (l : A.Acr0) ∈ A.PFil0 :=
  Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
theorem iA_dp (r : Res l K) (A : PAlg l) (n : ℕ) : IsDPMorphism (Wc.pd l r.k n) (A.pdPFil n) (iA r A n) :=
  RL.pd_mor _ _ _ _ _ _ ((algebraMap A.W A.Acr0).comp (A.sW.comp (WittVector.map r.s))) _ Ideal.Quotient.mk_surjective
    (pdI_l l (witt_unit l r.k)) (Wc.isPd l r.k n) (A.isPd_pdPFil n)
    (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, map_natCast]
      exact Ideal.mul_mem_left _ _ (l_pfil0 A))
    fun x => iA_mk' r A n x
theorem iA_le (r : Res l K) (A : PAlg l) (n : ℕ) : Wc.Im l r.k n ≤ (A.PFil n).comap (iA r A n) :=
  Ideal.map_le_iff_le_comap.1 (iA_dp r A n).1
theorem qq_over (r : Res l K) (A : PAlg l) (n : ℕ) :
    (qq A n).comp ((qs A).comp (gRes r)) =
      (Ideal.quotientMap _ (iA r A n) (iA_le r A n)).comp ((Wc.res l r.k n).comp r.ρ) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective l (r.ρ x)
  have e : qs A (gRes r x) = Ideal.Quotient.mk _ ((A.sW (WittVector.map r.s w)).coeff 0) := by
    change Ideal.Quotient.mk _ (A.s (r.s (r.ρ x))) = _
    rw [← hw, sW, WittVector.map_coeff, WittVector.map_coeff]; rfl
  rw [RingHom.comp_apply, RingHom.comp_apply, e, qq_mk, RingHom.comp_apply, RingHom.comp_apply, ← hw, Wc.res_coeff,
    Ideal.quotientMap_mk, iA_mk']
def phK (A : PAlg l) (n k : ℕ) : A.Acr n →+* A.Acr n := A.phi n ^ k
theorem phK_succ (A : PAlg l) (n k : ℕ) (x : A.Acr n) : phK A n (k + 1) x = A.phi n (phK A n k x) := by
  rw [phK, pow_succ']; rfl
theorem phK_zero (A : PAlg l) (n : ℕ) (x : A.Acr n) : phK A n 0 x = x := by
  rw [phK, pow_zero]; rfl
theorem phK_cris (A : PAlg l) (n k : ℕ) (a : Acris l) : phK A n k (A.cris n a) = A.cris n (Pb.Mid.phiA l k a) := by
  induction k with
  | zero => rw [phK_zero]; rfl
  | succ k ih => rw [phK_succ, ih, Pb.Mid.phiA_succ, A.phi_cris]
theorem phK_nat {A A' : PAlg l} (f : A ⟶ A') (n k : ℕ) (x : A.Acr n) : mapAcr f n (phK A n k x) = phK A' n k (mapAcr f n x) := by
  induction k with
  | zero => rw [phK_zero, phK_zero]
  | succ k ih => rw [phK_succ, phK_succ, mapAcr_phi, ih]
variable (r : Res l K) (M : Model l K) (n : ℕ)
def gObj (T : El (PQ M.p (gRes r))) : Thick (Wc.L l (B.schFn M.p) r.ρ n) where
  B := T.1.obj.Acr n
  i := iA r T.1.obj n
  J := T.1.obj.PFil n
  δ := T.1.obj.pdPFil n
  adm := ⟨fun _ => ⟨n, T.1.obj.pow_l_acr n⟩, fun h => absurd h (Fact.out : l.Prime).ne_zero⟩
  compat := iA_dp r T.1.obj n
  α := ()
  y := ⟨(Ideal.quotientMap _ (iA r T.1.obj n) (iA_le r T.1.obj n),
      (B.schFn M.p).Pt.map (CommRingCat.ofHom (qq T.1.obj n)) T.2.1), by
    have h := (B.schFn M.p).ov_map (CommRingCat.ofHom (qq T.1.obj n)) (y := T.2.1) (f := (qs T.1.obj).comp (gRes r)) T.2.2
    have e := qq_over r T.1.obj n
    exact e ▸ h⟩
  inα := trivial
  w _ := rfl
  x j := j.elim
  v j := j.elim
  s := 1
  hx j := j.elim
  hs := (Finset.prod_of_isEmpty (ι := Empty) _).trans (by simp)
  hv := (map_one _).trans (Finset.prod_of_isEmpty (ι := Empty) _).symm
def gam : El (PQ M.p (gRes r)) ⥤ Thick (Wc.L l (B.schFn M.p) r.ρ n) where
  obj := gObj r M n
  map {T T'} f := crHom (T := gObj r M n T) (T' := gObj r M n T') (mapAcr f.1.hom n) (iA_nat r f.1.hom n) (B.dd_map true f.1.hom n) fun h => by
    have hy : (B.schFn M.p).Pt.map (CommRingCat.ofHom (PAlg.mapQ f.1.hom (pFlat l))) T.2.1 = T'.2.1 := congrArg Subtype.val f.2
    change (B.schFn M.p).Pt.map (CommRingCat.ofHom (Ideal.quotientMap _ (mapAcr f.1.hom n) h))
      ((B.schFn M.p).Pt.map (CommRingCat.ofHom (qq T.1.obj n)) T.2.1) = (B.schFn M.p).Pt.map (CommRingCat.ofHom (qq T'.1.obj n)) T'.2.1
    rw [← hy]
    refine (Functor.map_comp_apply (B.schFn M.p).Pt (CommRingCat.ofHom (qq T.1.obj n)) _ T.2.1).symm.trans
      (Eq.trans (congrArg (fun g => (B.schFn M.p).Pt.map g T.2.1) ?_)
        (Functor.map_comp_apply (B.schFn M.p).Pt (CommRingCat.ofHom (PAlg.mapQ f.1.hom (pFlat l))) (CommRingCat.ofHom (qq T'.1.obj n)) T.2.1))
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.ofHom (qq_nat f.1.hom n)
  map_id T := Thick.Hom.ext (RingHom.ext (mapAcr_id n)) (funext fun j => j.elim)
  map_comp f g := Thick.Hom.ext (RingHom.ext (mapAcr_comp f.1.hom g.1.hom n)) (funext fun j => j.elim)
def gK (k : ℕ) (σ : WittVector l r.k →+* Acris l) (h : ∀ w, Pb.Mid.phiA l k (r.w w) = σ w) :
    CH.Mor (Wc.OM l (B.schFn M.p) r.ρ n) (CH.modF (AcrEl (PQ M.p (gRes r)) n)) σ where
  G := gam r M n
  τ T := { toFun := phK T.1.obj n k
           map_add' := map_add _
           map_smul' := fun w (x : T.1.obj.Acr n) => (map_mul (phK T.1.obj n k) (iA r T.1.obj n (Ideal.Quotient.mk _ w)) x).trans
             (congrArg (· * phK T.1.obj n k x) (by rw [iA_mk, phK_cris, h]; rfl)) }
  nat φ x := (phK_nat φ.1.hom n k x).symm
theorem phiA_zero (a : Acris l) : Pb.Mid.phiA l 0 a = a := by rw [Pb.Mid.phiA, pow_zero]; rfl
theorem phiA_zero' (w : WittVector l r.k) : Pb.Mid.phiA l 0 (r.w w) = r.w w := phiA_zero _
theorem l_qb (A : PAlg l) : (l : Qb A) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), A.natCast_l, map_zero]
theorem l_pq (A : PAlg l) (n : ℕ) : (l : A.Acr n ⧸ A.PFil n) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _)]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (l_pfil A n)
def psi (A : PAlg l) (N : ℕ) : A.U →+* Qb A :=
  Ideal.Quotient.lift _ ((Pb.Mid.frbN (l_qb A) N).comp ((Ideal.Quotient.mk _).comp (WittVector.constantCoeff (p := l) (R := A.A)))) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have e : (Ideal.Quotient.mk (Ideal.span {A.s (pFlat l)})) (WittVector.constantCoeff A.xi) = 0 := by
      rw [WittVector.constantCoeff_apply, xi_coeff, map_neg, neg_eq_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [map_mul, RingHom.comp_apply _ _ A.xi, RingHom.comp_apply _ _ A.xi, e, map_zero, mul_zero]
end UpperTheory.Ru.crystallineComparison


