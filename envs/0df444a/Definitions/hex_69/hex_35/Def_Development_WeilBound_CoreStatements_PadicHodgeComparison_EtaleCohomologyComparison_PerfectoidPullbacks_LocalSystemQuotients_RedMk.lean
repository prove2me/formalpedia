-- Prove2me | Definitions.hex_69.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_RedMk
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_RedMk
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:54:57.903217+00:00
-- url     : https://prove2.me/theorems/6935768d-ec81-534b-9313-e2324f0b8a04
-- title:
--   Red Mk
-- statement:
--   Definitions and structural lemmas for Red Mk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/RedMk.lean

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Theorems.hex_d1.hex_23.Thm_CrystallineSemistableComparison_PAlg_dp_red
import Theorems.hex_03.hex_ce.Thm_Formalism_Per6_Loc2_hom_ext
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_0d.hex_c7.Thm_GlobalTheory_LogCris_Thick_dpow_i
import Theorems.hex_72.hex_6e.Thm_GlobalTheory_LogCris_Thick_i_mem
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb.LsQ
open CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb.LsG
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O]
  {F : B.Fn O} {ρ : O →+* k}
abbrev lI {m : ℕ} (n : ℕ) (T : Thick (Wc.L l F ρ m)) : Ideal T.B :=
  Ideal.span {T.i (Ideal.Quotient.mk _ ((l : WittVector l k) ^ n))}
theorem lI_le {n : ℕ} (hn : n ≠ 0) (T : Thick (Wc.L l F ρ (n + 1))) : lI n T ≤ T.J := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact T.i_mem (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.2 (dvd_pow_self _ hn)))
theorem exists_factorial_mul_eq_pow_pow_in_span {n j : ℕ} (hn : n ≠ 0) (hj : j ≠ 0) :
    ∃ y ∈ Ideal.span {(l : WittVector l k) ^ n},
      (j.factorial : WittVector l k) * y = ((l : WittVector l k) ^ n) ^ j := by
  have hl : l.Prime := Fact.out
  obtain ⟨e, u, hu, hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero j) l hl.one_lt.ne'
  have he : e < j := by
    have h1 : e ≤ padicValNat l j.factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero j)).1 ⟨u, hfac⟩
    have h2 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero l hj
    have h3 : 1 ≤ l - 1 := by
      have := hl.two_le
      omega
    have h4 : padicValNat l j.factorial ≤ (l - 1) * padicValNat l j.factorial :=
      Nat.le_mul_of_pos_left _ h3
    omega
  have hunit : IsUnit (u : WittVector l k) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    rw [← WittVector.constantCoeff_apply, map_natCast]
    intro h0
    exact hu ((CharP.cast_eq_zero_iff k l u).1 h0)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hm1 : n * (j' + 1) = n * j' + n := by ring
  have hm2 : j' ≤ n * j' := Nat.le_mul_of_pos_left j' hnpos
  have hsum : e + (n * (j' + 1) - e - n) + n = n * (j' + 1) := by omega
  refine ⟨(↑(hunit.unit⁻¹) : WittVector l k) * (l : WittVector l k) ^ (n * (j' + 1) - e - n) *
      (l : WittVector l k) ^ n, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), ?_⟩
  rw [hfac, Nat.cast_mul, Nat.cast_pow]
  have hu1 : (u : WittVector l k) * ↑(hunit.unit⁻¹) = 1 := hunit.mul_val_inv
  calc (l : WittVector l k) ^ e * (u : WittVector l k) *
        ((↑(hunit.unit⁻¹) : WittVector l k) * (l : WittVector l k) ^ (n * (j' + 1) - e - n) *
          (l : WittVector l k) ^ n)
      = ((u : WittVector l k) * ↑(hunit.unit⁻¹)) * ((l : WittVector l k) ^ e *
          (l : WittVector l k) ^ (n * (j' + 1) - e - n) * (l : WittVector l k) ^ n) := by ring
    _ = (l : WittVector l k) ^ (e + (n * (j' + 1) - e - n) + n) := by
        rw [hu1, one_mul, ← pow_add, ← pow_add]
    _ = ((l : WittVector l k) ^ n) ^ (j' + 1) := by
        rw [← pow_mul, hsum]
theorem subPd {n : ℕ} (hn : n ≠ 0) (T : Thick (Wc.L l F ρ (n + 1))) : IsSubDPIdeal T.δ (lI n T ⊓ T.J) := by
  rw [inf_eq_left.2 (lI_le hn T)]
  refine (DividedPowers.span_isSubDPIdeal_iff ?_).2 ?_
  · rw [Set.singleton_subset_iff]
    exact lI_le hn T (Ideal.mem_span_singleton_self _)
  · intro j hj s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    have hmem : Ideal.Quotient.mk (Ideal.span {(l : WittVector l k) ^ (n + 1)}) ((l : WittVector l k) ^ n) ∈
        Wc.Im l k (n + 1) :=
      Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.2 (dvd_pow_self _ hn))
    rw [T.dpow_i j hmem]
    obtain ⟨y, hy, hyeq⟩ := exists_factorial_mul_eq_pow_pow_in_span (l := l) (k := k) hn hj
    have hpd := (CrystallineSemistableComparison.Wc.isPd l k (n + 1)).2 j ((l : WittVector l k) ^ n) y
      (Ideal.mem_span_singleton.2 (dvd_pow_self _ hn)) hyeq
    have hpd' : (Wc.bs l k (n + 1)).γ.dpow j
        (Ideal.Quotient.mk (Ideal.span {(l : WittVector l k) ^ (n + 1)}) ((l : WittVector l k) ^ n)) =
        Ideal.Quotient.mk (Ideal.span {(l : WittVector l k) ^ (n + 1)}) y := hpd
    rw [hpd']
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_mul, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
section Q
variable {n : ℕ} (hn : n ≠ 0)
theorem lI_mem (T : Thick (Wc.L l F ρ (n + 1))) (w : WittVector l k) (hw : w ∈ Ideal.span {(l : WittVector l k) ^ n}) :
    T.i (Ideal.Quotient.mk _ w) ∈ lI n T := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  rw [map_mul, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
def qi (T : Thick (Wc.L l F ρ (n + 1))) : Wc.Wm l k n →+* T.B ⧸ lI n T :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (lI n T)).comp (T.i.comp (Ideal.Quotient.mk _))) fun w hw =>
    Ideal.Quotient.eq_zero_iff_mem.2 (lI_mem T w hw)
theorem qi_mk (T : Thick (Wc.L l F ρ (n + 1))) (w : WittVector l k) :
    qi T (Ideal.Quotient.mk _ w) = Ideal.Quotient.mk _ (T.i (Ideal.Quotient.mk _ w)) := rfl
omit [PerfectRing k l] [CharP k l] in
theorem red_mk' (w : WittVector l k) : Wc.red l k n (Ideal.Quotient.mk _ w) = Ideal.Quotient.mk _ w := by
  exact CrystallineSemistableComparison.Wc.red_mk l k n w
theorem qi_red (T : Thick (Wc.L l F ρ (n + 1))) (r : Wc.Wm l k (n + 1)) :
    qi T (Wc.red l k n r) = Ideal.Quotient.mk _ (T.i r) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [red_mk', qi_mk]
def qe (T : Thick (Wc.L l F ρ (n + 1))) : T.B ⧸ T.J →+* (T.B ⧸ lI n T) ⧸ T.J.map (Ideal.Quotient.mk (lI n T)) :=
  Ideal.quotientMap _ (Ideal.Quotient.mk _) Ideal.le_comap_map
def qy (T : Thick (Wc.L l F ρ (n + 1))) :
    Wc.Wm l k n ⧸ Wc.Im l k n →+* (T.B ⧸ lI n T) ⧸ T.J.map (Ideal.Quotient.mk (lI n T)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (qi T)) fun a ha => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
    rw [← red_mk', qi_red]
    exact Ideal.mem_map_of_mem _ (T.i_mem (Ideal.mem_map_of_mem _ hb))
theorem qy_res (T : Thick (Wc.L l F ρ (n + 1))) (c : k) :
    qy T (Wc.res l k n c) = qe T (T.y.1.1 (Wc.res l k (n + 1) c)) := by
  have hx : WittVector.constantCoeff (WittVector.teichmuller l c) = c := by
    rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [← hx, CrystallineSemistableComparison.Wc.res_coeff, CrystallineSemistableComparison.Wc.res_coeff]
  show Ideal.Quotient.mk _ (qi T (Ideal.Quotient.mk _ (WittVector.teichmuller l c))) = _
  rw [qi_mk]
  rw [show T.y.1.1 (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (WittVector.teichmuller l c))) =
      Ideal.Quotient.mk T.J (T.i (Ideal.Quotient.mk _ (WittVector.teichmuller l c))) from T.w _]
  rfl
def qT (T : Thick (Wc.L l F ρ (n + 1))) : Thick (Wc.L l F ρ n) where
  B := T.B ⧸ lI n T
  i := qi T
  J := T.J.map (Ideal.Quotient.mk _)
  δ := DividedPowers.Quotient.dividedPowers T.δ (subPd hn T)
  adm := ⟨fun h => by
      have := (T.adm.1 h).map (Ideal.Quotient.mk (lI n T))
      rwa [map_natCast] at this,
    fun h => absurd h (Fact.out : l.Prime).ne_zero⟩
  compat := by
    refine ⟨?_, fun a ha => ?_⟩
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
      rw [Ideal.mem_comap, ← red_mk', qi_red]
      exact Ideal.mem_map_of_mem _ (T.i_mem (Ideal.mem_map_of_mem _ hb))
    · obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
      have hb' : Ideal.Quotient.mk (Ideal.span {(l : WittVector l k) ^ (n + 1)}) b ∈ Wc.Im l k (n + 1) :=
        Ideal.mem_map_of_mem _ hb
      change (DividedPowers.Quotient.dividedPowers T.δ (subPd hn T)).dpow _ (qi T _) = qi T ((Wc.pd l k n).dpow _ _)
      rw [← red_mk', (Wc.dp_red l k n).2 _ hb', qi_red, qi_red,
        DividedPowers.Quotient.dpow_apply T.δ (subPd hn T) (T.i_mem hb'), T.dpow_i _ hb']
  α := ()
  y := ⟨(qy T, F.Pt.map (CommRingCat.ofHom (qe T)) T.y.1.2), by
    have h := F.ov_map (CommRingCat.ofHom (qe T)) T.y.2
    convert h using 1
    ext c
    exact qy_res T (ρ c)⟩
  inα := trivial
  w _ := rfl
  x j := j.elim
  v j := j.elim
  s := 1
  hx j := j.elim
  hs := by
    change ∏ j : Empty, _ = _
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    simp
  hv := by
    change _ = ∏ j : Empty, _
    rw [Finset.univ_eq_empty, Finset.prod_empty, map_one]
theorem lI_map {T T' : Thick (Wc.L l F ρ (n + 1))} (f : T ⟶ T') : lI n T ≤ (lI n T').comap f.φ := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, f.comm]
  exact Ideal.mem_span_singleton_self _
def qφ {T T' : Thick (Wc.L l F ρ (n + 1))} (f : T ⟶ T') : T.B ⧸ lI n T →+* T'.B ⧸ lI n T' :=
  Ideal.quotientMap _ f.φ (lI_map f)
theorem qφ_le {T T' : Thick (Wc.L l F ρ (n + 1))} (f : T ⟶ T') :
    T.J.map (Ideal.Quotient.mk (lI n T)) ≤ (T'.J.map (Ideal.Quotient.mk (lI n T'))).comap (qφ f) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, Ideal.mem_comap]
  exact Ideal.mem_map_of_mem _ (f.hle ha)
theorem qpt {T T' : Thick (Wc.L l F ρ (n + 1))} (f : T ⟶ T') :
    F.Pt.map (CommRingCat.ofHom (Ideal.quotientMap _ (qφ f) (qφ_le f))) (F.Pt.map (CommRingCat.ofHom (qe T)) T.y.1.2) =
      F.Pt.map (CommRingCat.ofHom (qe T')) T'.y.1.2 := by
  have hpt : F.Pt.map (CommRingCat.ofHom (Ideal.quotientMap T'.J f.φ f.hle)) T.y.1.2 = T'.y.1.2 :=
    congrArg (fun z => z.1.2) f.pt
  have hcomp : CommRingCat.ofHom (qe T) ≫ CommRingCat.ofHom (Ideal.quotientMap _ (qφ f) (qφ_le f)) =
      CommRingCat.ofHom (Ideal.quotientMap T'.J f.φ f.hle) ≫ CommRingCat.ofHom (qe T') :=
    CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun b => rfl))
  rw [← hpt, ← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply, hcomp]
def qmap {T T' : Thick (Wc.L l F ρ (n + 1))} (f : T ⟶ T') : qT hn T ⟶ qT hn T' where
  φ := qφ f
  u j := j.elim
  comm r := by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk _ (f.φ (T.i _)) = Ideal.Quotient.mk _ (T'.i _)
    rw [f.comm]
  dp := ⟨Ideal.map_le_iff_le_comap.2 (qφ_le f), fun a ha => by
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
    change (DividedPowers.Quotient.dividedPowers T'.δ (subPd hn T')).dpow _ (Ideal.Quotient.mk _ (f.φ b)) =
      qφ f ((DividedPowers.Quotient.dividedPowers T.δ (subPd hn T)).dpow _ (Ideal.Quotient.mk _ b))
    rw [DividedPowers.Quotient.dpow_apply _ _ hb, DividedPowers.Quotient.dpow_apply _ _ (show f.φ b ∈ T'.J from f.hle hb), f.dp.2 b hb]
    rfl⟩
  hle := qφ_le f
  pt := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · refine Ideal.Quotient.ringHom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun w => ?_))
      change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (f.φ (T.i _))) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (T'.i _))
      rw [f.comm]
    · exact qpt f
  hx j := j.elim
  hs := by
    change (1 : (T'.B ⧸ lI n T')ˣ) = (∏ j : Empty, _) * Units.map (qφ f).toMonoidHom 1
    rw [Finset.univ_eq_empty, Finset.prod_empty, map_one, one_mul]
  hv j := j.elim
def qF : Thick (Wc.L l F ρ (n + 1)) ⥤ Thick (Wc.L l F ρ n) where
  obj := qT hn
  map := qmap hn
  map_id _ := Thick.Hom.ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)) (funext fun j => j.elim)
  map_comp _ _ := Thick.Hom.ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)) (funext fun j => j.elim)
end Q
section Cmp
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (A : C ⥤ CommAlgCat.{0} R) (l n : ℕ)
def qM : CH.Mor (CH.modF A) (sq (IdF.top A) (IdF.span A ((l : R) ^ n))) (RingHom.id R) where
  G := 𝟭 C
  τ T := { toFun := fun x => sqMk (IdF.top A) (IdF.span A ((l : R) ^ n)) (show A.obj T from x) trivial
           map_add' := fun x y => Subtype.ext (map_add (Ideal.Quotient.mk _) (show A.obj T from x) y)
           map_smul' := fun r x => Subtype.ext (by
             change Ideal.Quotient.mkₐ R _ (r • (show A.obj T from x)) = r • Ideal.Quotient.mkₐ R _ (show A.obj T from x)
             rw [map_smul]) }
  nat _ _ := rfl
def cmpq : Cx.Hom (quo l (CH.cx (CH.modF A)) n) (CH.cx (sq (IdF.top A) (IdF.span A ((l : R) ^ n)))) (RingHom.id R) where
  f i := Submodule.liftQ _ ((qM A l n).pullC i) (by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    funext s
    refine Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    change (((l : R) ^ n) • (show A.obj _ from y (s ⋙ 𝟭 C))) ∈ Ideal.span _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  comm i x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (qM A l n).d_pullC i y
end Cmp
end CrystallineSemistableComparison.Pb.LsQ
end


