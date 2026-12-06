-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.Di.untw_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:46:41.952564+00:00
-- url     : https://prove2.me/submissions/14aca97a-c90b-4525-8386-0ff08bab7060

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_0c.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_CupOneRight
import Theorems.hex_c1.hex_cf.Thm_GlobalTheory_T_tateTwistCup_unit_and_primitiveRoot_classes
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
import Theorems.hex_10.hex_72.Thm_LateralTheory_EtaleTrace_LRingPf_cast_cast
import Theorems.hex_e0.hex_63.Thm_LateralTheory_EtaleTrace_LRingPf_cup_cast_left
import Theorems.hex_8a.hex_40.Thm_LateralTheory_EtaleTrace_LRingPf_cup_cast_right
import Theorems.hex_d3.hex_25.Thm_LateralTheory_EtaleTrace_LRingPf_pull_cast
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di
open scoped TensorProduct
namespace UpperTheory.Gal.KunnethLefschetz.Di.PUntw
open LateralTheory.EtaleTrace.LRingPf
private theorem inv_sch {q : ℕ} {X : Scheme.{0}} (hq : IsUnit (q : Γ(X, ⊤))) : Inv q (sch.obj X) := by
  intro U ⟨f⟩
  have h := hq.map (Scheme.Hom.appTop f).hom
  simpa using h
private theorem swap0 (h6 : DivisorRingCompatibility) {q : ℕ} [NeZero q] {E : Spc} {m d n i t s w : ℤ}
    (a : Ht q E m i) (c : Ht q E d t) (ρ : Ht q E 0 s)
    (hn : m + (d + 0) = n) (hi : i + (t + s) = w) (hn' : m + 0 + d = n) (hi' : i + s + t = w) :
    Ht.cast hn hi (cup q a (cup q c ρ)) = Ht.cast hn' hi' (cup q (cup q a ρ) c) := by
  have hc : cup q c ρ = Ht.cast (by ring) (by ring) (cup q ρ c) := by
    rw [(h6 q E).2.2 c ρ]
    simp
  have hA : cup q (cup q a ρ) c = Ht.cast (by ring) (by ring) (cup q a (cup q ρ c)) :=
    (h6 q E).2.1 a ρ c
  rw [hc, cup_cast_right, LRingPf.cast_cast, hA, LRingPf.cast_cast]
private theorem cup_one_right (h6 : DivisorRingCompatibility) {q : ℕ} [NeZero q] {E : Spc} (hE : Inv q E) {m t : ℤ}
    (a : Ht q E m t) (hn : m + 0 = m) (ht : t + 0 = t) : Ht.cast hn ht (cup q a (one q E)) = a := by
  have hc : cup q a (one q E) = Ht.cast (by ring) (by ring) (cup q (one q E) a) := by
    rw [(h6 q E).2.2 a (one q E)]
    simp
  have hu : cup q (one q E) a = Ht.cast (by ring) (by ring) a := (h6 q E).1 hE a
  rw [hc, hu, LRingPf.cast_cast, LRingPf.cast_cast]
  rfl
private theorem root_idx {q : ℕ} {X : Scheme.{0}} (ζ : Prim q Γ(X, ⊤)) {i j : ℤ} (h : i = j) :
    rootClass j ζ = Ht.cast rfl h (rootClass i ζ) := by
  subst h; rfl
private theorem two_roots (h6 : DivisorRingCompatibility) {q : ℕ} [NeZero q] {X : Scheme.{0}} (hE : Inv q (sch.obj X))
    (ζ : Prim q Γ(X, ⊤)) {m t i j : ℤ} (a : Ht q (sch.obj X) m t) (hij : i + j = 0)
    (hn : m + 0 + 0 = m) (ht : t + i + j = t) :
    Ht.cast hn ht (cup q (cup q a (rootClass i ζ)) (rootClass j ζ)) = a := by
  have hA : cup q (cup q a (rootClass i ζ)) (rootClass j ζ) =
      Ht.cast (by ring) (by ring) (cup q a (cup q (rootClass i ζ) (rootClass j ζ))) :=
    (h6 q (sch.obj X)).2.1 a _ _
  rw [hA, ((GlobalTheory.T.tateTwistCup_unit_and_primitiveRoot_classes q).2 X ζ i j).1, root_idx ζ hij.symm, ((GlobalTheory.T.tateTwistCup_unit_and_primitiveRoot_classes q).2 X ζ 0 0).2,
    LRingPf.cast_cast, LRingPf.cast_cast, cup_cast_right, LRingPf.cast_cast]
  exact cup_one_right h6 hE a (by ring) (by ring)
private theorem bij_root (h6 : DivisorRingCompatibility) {q : ℕ} [NeZero q] {X : Scheme.{0}} (hE : Inv q (sch.obj X))
    (ζ : Prim q Γ(X, ⊤)) (m w : ℤ) :
    Function.Bijective fun a : Ht q (sch.obj X) m 0 =>
      Ht.cast (add_zero m) (zero_add w) (cup q a (rootClass w ζ)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => Ht.cast (add_zero m) (add_neg_cancel w) (cup q b (rootClass (-w) ζ)), ?_, ?_⟩
  · intro a
    simp only
    rw [cup_cast_left, LRingPf.cast_cast]
    exact two_roots h6 hE ζ a (add_neg_cancel w) (by ring) (by ring)
  · intro b
    simp only
    rw [cup_cast_left, LRingPf.cast_cast]
    exact two_roots h6 hE ζ b (neg_add_cancel w) (by ring) (by ring)
private theorem term (hI : In) (hR : RootNat) (hP : PowRoot) {q : ℕ} [NeZero q] {E Z : Scheme.{0}} (r : E ⟶ Z)
    (ζ : Prim q Γ(Z, ⊤)) (x : Ht q (sch.obj E) 2 1) (n : ℤ) (j : ℕ) (a : Ht q (sch.obj Z) (n - 2 * (j : ℤ)) 0) :
    cup0 q (sub_add_cancel n _) (pull _ (sch.map r) _ _ a)
        (pow0 q (untw q x (rootClass (-1) (ζ.map r.appTop.hom))) j) =
      ((cup q (pull _ (sch.map r) _ _ (Ht.cast (add_zero _) (zero_add _) (cup q a (rootClass ((0 : ℤ) - (j : ℤ)) ζ))))
        (cpow q x j)).cast (by ring) (by ring) : Ht q _ n 0) := by
  have h6 := hI.a6ring
  have hN := (hI.a6nat q).1 (sch.map r) a (rootClass ((0 : ℤ) - (j : ℤ)) ζ)
  rw [hP hI q (ζ.map r.appTop.hom) x j]
  simp only [cup0]
  rw [cup_cast_right, LRingPf.cast_cast, pull_cast, hN, hR q _ r ζ, cup_cast_left, LRingPf.cast_cast,
    root_idx (ζ.map r.appTop.hom) (show (0 : ℤ) - j = -j by ring), cup_cast_right, cup_cast_right,
    LRingPf.cast_cast]
  exact swap0 h6 _ _ _ _ _ _ _
end UpperTheory.Gal.KunnethLefschetz.Di.PUntw
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di
open scoped TensorProduct
open UpperTheory.Gal.KunnethLefschetz.Di.PUntw
namespace UpperTheory.Gal.KunnethLefschetz.Di
theorem _root_.solution :
    UpperTheory.Gal.KunnethLefschetz.Di.Untw := by
  intro hI hR hP q _ N E Z r ζ x hT n
  have h6 := hI.a6ring
  have hE : Inv q (sch.obj Z) := inv_sch ζ.2.1
  let Φ : ((j : Fin N) → Ht q (sch.obj Z) (n - 2 * ((j : ℕ) : ℤ)) 0) →
      ((j : Fin N) → Ht q (sch.obj Z) (n - 2 * ((j : ℕ) : ℤ)) ((0 : ℤ) - ((j : ℕ) : ℤ))) :=
    fun a j => Ht.cast (add_zero _) (zero_add _) (cup q (a j) (rootClass ((0 : ℤ) - ((j : ℕ) : ℤ)) ζ))
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro a b h
      funext j
      exact (bij_root h6 hE ζ _ _).1 (congrFun h j)
    · intro c
      choose a ha using fun j : Fin N => (bij_root h6 hE ζ _ ((0 : ℤ) - ((j : ℕ) : ℤ))).2 (c j)
      exact ⟨a, funext ha⟩
  have hc := (hT n 0).comp hΦ
  convert hc using 1
  funext a
  simp only [Function.comp, Φ]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact term hI hR hP r ζ x n j (a j)
end UpperTheory.Gal.KunnethLefschetz.Di
