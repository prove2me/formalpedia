-- Prove2me | Definitions.hex_e9.hex_ca.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PullbackFinRelation
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PullbackFinRelation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:04:09.271168+00:00
-- url     : https://prove2.me/theorems/e9cab023-d025-5aad-b295-c7c515de328c
-- title:
--   Pullback Fin Relation
-- statement:
--   Definitions and structural lemmas for Pullback Fin Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/PullbackFinRelation.lean

import Definitions.hex_54.hex_42.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GalAwayCongr
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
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
import Theorems.hex_bd.hex_7a.Thm_GroundTheory_PAdicHodge_ACris_bCris_fixed_mem_maxUnramified
import Theorems.hex_3a.hex_a9.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap
import Theorems.hex_73.hex_b5.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_algebraMap
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_29.hex_5f.Thm_GroundTheory_PAdicHodge_ACris_iota_algebraMap
import Theorems.hex_93.hex_10.Thm_GroundTheory_PAdicHodge_AInf_coe_untilt_gal
import Theorems.hex_10.hex_42.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_coeff
import Theorems.hex_b3.hex_2f.Thm_GroundTheory_PAdicHodge_EigenWitt_norm_natCast_p_lt_one
import Theorems.hex_13.hex_d3.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_isUnit_iff_norm_untilt
import Theorems.hex_28.hex_1b.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_thetaBDeRhamPlusField_wittToBDeRhamPlus
import Theorems.hex_7e.hex_51.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_eq_zero_iff
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_a4.hex_8c.Thm_GroundTheory_PAdicHodge_exists_lt_norm_pow_sub_lt
import Theorems.hex_93.hex_f4.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_5e.hex_f2.Thm_GroundTheory_PAdicHodge_norm_galCp
import Theorems.hex_f5.hex_08.Thm_GroundTheory_PAdicHodge_norm_natCast_p_lt_one
import Theorems.hex_db.hex_de.Thm_GroundTheory_PAdicHodge_norm_sub_le_max_of_ultrametric
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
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
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison GroundTheory.PAdicHodge
namespace UpperTheory.Ru.crystallineComparison.PBI
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
section
set_option backward.isDefEq.respectTransparency false
theorem coe_sub_oc (a b : OC l) : ((a - b : OC l) : ℂ_[l]) = (a : ℂ_[l]) - (b : ℂ_[l]) := rfl
theorem rho_zero (r : Res l K) (d : OK l K) (h : ‖((okToOC l K d : OC l) : ℂ_[l])‖ < 1) : r.ρ d = 0 := by
  by_contra h0
  have hu : IsUnit (r.s (r.ρ d)) := (IsUnit.mk0 _ h0).map r.s
  have h1 := (IsPerfectoidField.isUnit_iff_norm_untilt (K := ℂ_[l]) l).1 hu
  have h2 := r.hs d
  rw [coe_sub_oc] at h2
  have h3 : ‖((PreTilt.untilt (r.s (r.ρ d)) : OC l) : ℂ_[l])‖ < 1 := by
    have e : ((PreTilt.untilt (r.s (r.ρ d)) : OC l) : ℂ_[l]) =
        (((PreTilt.untilt (r.s (r.ρ d)) : OC l) : ℂ_[l]) - ((okToOC l K d : OC l) : ℂ_[l])) + ((okToOC l K d : OC l) : ℂ_[l]) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 h)
  exact absurd h1 h3.ne
theorem pow_fix (r : Res l K) (a : r.k) : ∃ f : ℕ, 0 < f ∧ a ^ l ^ f = a := by
  obtain ⟨x, rfl⟩ := r.surj a
  have hc : ‖((x : K) : PadicAlgCl l)‖ ≤ 1 := mem_normInteger.1 x.2
  obtain ⟨k₀, k₁, hlt, hn⟩ := exists_lt_norm_pow_sub_lt hc one_pos (fun k => l ^ k)
  have hd := rho_zero r (x ^ l ^ k₁ - x ^ l ^ k₀) (by
    have e : ((okToOC l K (x ^ l ^ k₁ - x ^ l ^ k₀) : OC l) : ℂ_[l]) =
        clToC l (((x : K) : PadicAlgCl l) ^ l ^ k₁ - ((x : K) : PadicAlgCl l) ^ l ^ k₀) := by
      simp [okToOC]
    rw [e, norm_clToC]
    exact hn)
  rw [map_sub, map_pow, map_pow, sub_eq_zero] at hd
  refine ⟨k₁ - k₀, by omega, ?_⟩
  have h0 : ((r.ρ x) ^ l ^ (k₁ - k₀) - r.ρ x) ^ l ^ k₀ = 0 := by
    rw [sub_pow_char_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le, hd, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) |>.1 h0)
theorem untilt_pow' (x : Ob l) (n : ℕ) :
    ((PreTilt.untilt (x ^ n) : OC l) : ℂ_[l]) = ((PreTilt.untilt x : OC l) : ℂ_[l]) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, untilt_mul]; simp [ih]
theorem gfix (r : Res l K) (g : Gal(PadicAlgCl l/K)) (a : r.k) : EigenWitt.galFlat g (r.s a) = r.s a := by
  obtain ⟨f, hf, haf⟩ := pow_fix r a
  obtain ⟨x, rfl⟩ := r.surj a
  have hq : 1 < l ^ f := Nat.one_lt_pow hf.ne' (Fact.out : l.Prime).one_lt
  have hu : (r.s (r.ρ x)) ^ l ^ f = r.s (r.ρ x) := by rw [← map_pow, haf]
  have hv : (EigenWitt.galFlat g (r.s (r.ρ x))) ^ l ^ f = EigenWitt.galFlat g (r.s (r.ρ x)) := by
    rw [← map_pow, hu]
  by_contra hne
  obtain ⟨u, hudef⟩ : ∃ u, u = r.s (r.ρ x) := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v, v = EigenWitt.galFlat g u := ⟨_, rfl⟩
  rw [← hudef] at hu hv hne
  rw [← hvdef] at hv hne
  have he0 : v - u ≠ 0 := sub_ne_zero.2 hne
  have hee : (v - u) ^ l ^ f = v - u := by rw [sub_pow_char_pow, hu, hv]
  have hc : ‖((PreTilt.untilt u : OC l) : ℂ_[l]) - ((okToOC l K x : OC l) : ℂ_[l])‖ < 1 := by
    have := r.hs x
    rw [coe_sub_oc, ← hudef] at this
    exact this
  have hsv : ((PreTilt.untilt v : OC l) : ℂ_[l]) = g • ((PreTilt.untilt u : OC l) : ℂ_[l]) := by
    rw [hvdef]; exact AInf.coe_untilt_gal g u
  have hgx : g • ((okToOC l K x : OC l) : ℂ_[l]) = ((okToOC l K x : OC l) : ℂ_[l]) :=
    congrArg Subtype.val (galOC_okToOC g x)
  have hc' : ‖((PreTilt.untilt v : OC l) : ℂ_[l]) - ((okToOC l K x : OC l) : ℂ_[l])‖ < 1 := by
    rw [hsv, ← hgx, ← smul_sub]
    have h5 := norm_galCp g (((PreTilt.untilt u : OC l) : ℂ_[l]) - ((okToOC l K x : OC l) : ℂ_[l]))
    exact (show ‖g • (((PreTilt.untilt u : OC l) : ℂ_[l]) - ((okToOC l K x : OC l) : ℂ_[l]))‖ = _ from h5).trans_lt hc
  have hl : ‖(l : ℂ_[l])‖ < 1 := norm_natCast_p_lt_one
  have h1 := norm_untilt_add_sub_le (K := ℂ_[l]) (p := l) (v - u) u
  rw [sub_add_cancel] at h1
  have h2 : ‖((PreTilt.untilt (v - u) : OC l) : ℂ_[l])‖ < 1 := by
    have e : ((PreTilt.untilt (v - u) : OC l) : ℂ_[l]) =
        (((PreTilt.untilt v : OC l) : ℂ_[l]) - ((okToOC l K x : OC l) : ℂ_[l])) -
        (((PreTilt.untilt u : OC l) : ℂ_[l]) - ((okToOC l K x : OC l) : ℂ_[l])) -
        (((PreTilt.untilt v : OC l) : ℂ_[l]) - (((PreTilt.untilt (v - u) : OC l) : ℂ_[l]) + ((PreTilt.untilt u : OC l) : ℂ_[l]))) := by ring
    rw [e]
    refine (norm_sub_le_max_of_ultrametric _ _).trans_lt (max_lt ((norm_sub_le_max_of_ultrametric _ _).trans_lt (max_lt hc' hc)) (h1.trans_lt hl))
  have h3 : ‖((PreTilt.untilt (v - u) : OC l) : ℂ_[l])‖ ^ l ^ f = ‖((PreTilt.untilt (v - u) : OC l) : ℂ_[l])‖ := by
    rw [← norm_pow, ← untilt_pow', hee]
  have h4 : 0 < ‖((PreTilt.untilt (v - u) : OC l) : ℂ_[l])‖ := by
    refine norm_pos_iff.2 fun h => he0 ((IsPerfectoidField.untilt_eq_zero_iff (K := ℂ_[l]) l).1 (Subtype.ext h))
  exact absurd h3 (pow_lt_self_of_lt_one₀ h4 h2 hq).ne
end
local notation "hE" => (untilt_epsilon (p := l))
local notation "hZ" => (untilt_frobeniusEquiv_symm_epsilon_ne_one (p := l))
variable (l) in
def fB : Acris l →+* ACris.BCris (untilt_epsilon (p := l)) :=
  (algebraMap (ACris.BCrisPlus ℂ_[l] l) (ACris.BCris (untilt_epsilon (p := l)))).comp
    (algebraMap (Acris l) (ACris.BCrisPlus ℂ_[l] l))
theorem iB_fB (a : Acris l) : ACris.iotaB hE hZ (fB l a) = DeRhamPotentiallySemistable.DRPst.iC l a := by
  change ACris.iotaB hE hZ (algebraMap (ACris.BCrisPlus ℂ_[l] l) _ (algebraMap (Acris l) _ a)) = _
  rw [ACris.iotaB_algebraMap, ACris.iotaPlus_algebraMap]
  rfl
theorem galB_fB (σ : Gal(PadicAlgCl l/K)) (a : Acris l) :
    ACris.galB hE σ (fB l a) = fB l (ACris.galCris σ a) := by
  change ACris.galB hE σ (algebraMap (ACris.BCrisPlus ℂ_[l] l) _ (algebraMap (Acris l) _ a)) = _
  rw [ACris.galB_algebraMap]
  exact congrArg _ (ACris.galPlus_algebraMap σ a)
theorem galCris_w (r : Res l K) (σ : Gal(PadicAlgCl l/K)) (w : WittVector l r.k) :
    ACris.galCris σ (r.w w) = r.w w := by
  have h : σ • (WittVector.map r.s w) = WittVector.map r.s w := by
    ext n
    rw [AInf.gal_smul_coeff, WittVector.map_coeff]
    exact gfix r σ _
  have h2 := ACris.gal_smul_algebraMap σ (WittVector.map r.s w)
  rw [h] at h2
  exact h2
def tau (r : Res l K) : WittVector l r.k →+* OC l :=
  (WittVector.fontaineTheta (OC l) l).comp (WittVector.map r.s)
theorem hT [FiniteDimensional ℚ_[l] K] (r : Res l K) (w : WittVector l r.k) :
    ∃ k ∈ maxUnramified l K,
      DeRhamPotentiallySemistable.DRPst.iC l (r.w w) = algebraMap (BDeRhamPlus (normInteger ℂ_[l]) l) (BDeRham (normInteger ℂ_[l]) l) (algClToBdR l k) ∧
      clToC l k = ((tau r w : OC l) : ℂ_[l]) := by
  obtain ⟨k, hk, h⟩ := ACris.bCris_fixed_mem_maxUnramified hE hZ (K := K) (fB l (r.w w)) (fun σ => by
    rw [galB_fB, galCris_w])
  rw [iB_fB] at h
  refine ⟨k, hk, h, ?_⟩
  have h1 : ACris.iota ℂ_[l] l (r.w w) = algClToBdR l k :=
    IsFractionRing.injective (BDeRhamPlus (normInteger ℂ_[l]) l) (BDeRham (normInteger ℂ_[l]) l) h
  have h2 := congrArg (thetaAlgHom l) h1
  rw [thetaAlgHom_algClToBdR] at h2
  have h3 : r.w w = algebraMap (Ainf l) (Acris l) (WittVector.map r.s w) := rfl
  rw [h3, ACris.iota_algebraMap] at h2
  have h4 : thetaAlgHom l (wittToBDeRhamPlus (normInteger ℂ_[l]) l (WittVector.map r.s w)) = ((tau r w : OC l) : ℂ_[l]) :=
    IsPerfectoidField.thetaBDeRhamPlusField_wittToBDeRhamPlus l (WittVector.map r.s w)
  exact h2.symm.trans h4
end UpperTheory.Ru.crystallineComparison.PBI


