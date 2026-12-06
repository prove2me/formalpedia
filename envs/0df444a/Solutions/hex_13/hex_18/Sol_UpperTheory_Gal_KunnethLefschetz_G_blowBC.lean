-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.blowBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:48:32.408492+00:00
-- url     : https://prove2.me/submissions/70f4cff9-b53c-4603-9682-3efa1d554c66

import Definitions.hex_f5.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_BlowOfBl
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_PresBC
import Definitions.hex_84.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_CoordBC
import Definitions.hex_59.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowBC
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
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_ee.hex_2c.Thm_GroundTheory_PAdicHodge_Moves_inv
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.Onto TopologicalSpace
namespace UpperTheory.Gal.KunnethLefschetz.G
variable {W Z Y W' Z' Y' : Scheme.{0}}
private lemma range_pb {i : W ⟶ Z} {i' : W' ⟶ Z'} {a : Z' ⟶ Z} {b : W' ⟶ W} (h : IsPullback b i' i a) :
    Set.range i' = a ⁻¹' Set.range i := by
  rw [← Scheme.Pullback.range_fst a i]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨h.flip.isoPullback.hom w, by rw [← Scheme.Hom.comp_apply, h.flip.isoPullback_hom_fst]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨h.flip.isoPullback.inv y, by rw [← Scheme.Hom.comp_apply, h.flip.isoPullback_inv_fst]⟩
private lemma iso_pb {π : Y ⟶ Z} {π' : Y' ⟶ Z'} {a : Z' ⟶ Z} {c : Y' ⟶ Y} (h : IsPullback c π' π a) (U : Z.Opens)
    (hi : IsIso (π ∣_ U)) : IsIso (π' ∣_ (a ⁻¹ᵁ U)) := by
  have R1 := isPullback_morphismRestrict π' (a ⁻¹ᵁ U)
  have R2 := (isPullback_morphismRestrict π U).flip
  have Rect := R1.flip.paste_horiz h
  rw [← morphismRestrict_ι a U] at Rect
  have comm : ((π' ⁻¹ᵁ (a ⁻¹ᵁ U)).ι ≫ c) ≫ π = (π' ∣_ (a ⁻¹ᵁ U) ≫ a ∣_ U) ≫ U.ι := by
    simpa only [Category.assoc] using Rect.w
  have sq := IsPullback.of_right (h₁₁ := R2.lift _ _ comm) (v₁₂ := π ∣_ U)
    (by rw [R2.lift_fst]; exact Rect) (R2.lift_snd _ _ comm) R2
  exact sq.isIso_snd_of_isIso
private lemma secPb_f (D : E.LineData Y) (c : Y' ⟶ Y) (C : Y.Opens) (σ : (C : Scheme.{0}) ⟶ D.Y) (hσ : σ ≫ D.f = C.ι) :
    secPb D c C σ hσ ≫ (D.pb c).f = (c ⁻¹ᵁ C).ι := pullback.lift_snd _ _ _
private lemma secPb_fst (D : E.LineData Y) (c : Y' ⟶ Y) (C : Y.Opens) (σ : (C : Scheme.{0}) ⟶ D.Y) (hσ : σ ≫ D.f = C.ι) :
    (show _ ⟶ pullback D.f c from secPb D c C σ hσ) ≫ pullback.fst D.f c = (c ∣_ C) ≫ σ := pullback.lift_fst _ _ _
private lemma loc_pb (D : E.LineData Y) (c : Y' ⟶ Y) (h : sSup (Pb.𝒱D D) = ⊤) : sSup (Pb.𝒱D (D.pb c)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : c y ∈ sSup (Pb.𝒱D D) := by rw [h]; trivial
  obtain ⟨C, ⟨σ, hσ⟩, hC⟩ := Opens.mem_sSup.1 hy
  exact Opens.mem_sSup.2 ⟨c ⁻¹ᵁ C, ⟨secPb D c C σ hσ, secPb_f D c C σ hσ⟩, hC⟩
private lemma topIso_nat (c : Y' ⟶ Y) (C : Y.Opens) :
    c.app C ≫ (c ⁻¹ᵁ C).topIso.inv = C.topIso.inv ≫ (c ∣_ C).appTop := by
  simp [Scheme.Hom.appTop, morphismRestrict_app, Scheme.Opens.topIso_inv]
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
private lemma eqn_pb {π : Y ⟶ Z} {π' : Y' ⟶ Z'} {a : Z' ⟶ Z} {c : Y' ⟶ Y} (h : IsPullback c π' π a) (V : Z.Opens)
    (C : Y.Opens) (hC : C ≤ π ⁻¹ᵁ V) (hC' : c ⁻¹ᵁ C ≤ π' ⁻¹ᵁ (a ⁻¹ᵁ V)) (t : Γ(Z, V)) :
    (c ∣_ C).appTop.hom (C.topIso.inv.hom ((π.appLE V C hC).hom t)) =
      (c ⁻¹ᵁ C).topIso.inv.hom ((π'.appLE (a ⁻¹ᵁ V) (c ⁻¹ᵁ C) hC').hom ((a.app V).hom t)) := by
  have e : π.appLE V C hC ≫ c.app C = a.app V ≫ π'.appLE (a ⁻¹ᵁ V) (c ⁻¹ᵁ C) hC' := by
    rw [Scheme.Hom.app_eq_appLE c, Scheme.Hom.appLE_comp_appLE, ← Scheme.Hom.comp_appLE]
    simp only [h.w]
  have e2 := congr($(e) ≫ (c ⁻¹ᵁ C).topIso.inv)
  rw [Category.assoc, Category.assoc, topIso_nat] at e2
  exact congr($(e2).hom t)
end UpperTheory.Gal.KunnethLefschetz.G
end
end

set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.Onto TopologicalSpace
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
variable {W Z Y W' Z' Y' : Scheme.{0}}
namespace UpperTheory.Gal.KunnethLefschetz.G
theorem _root_.solution : BlowBC := by
  intro K K' _ _ φ W Z Y W' Z' Y' q i π D d q' i' π' a b c hq hb hc ⟨B⟩
  have hcl : IsClosedImmersion i := B.closed
  refine ⟨{
    closed := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hb hcl
    f := fun {V} e => B.f ((show V ⟶ pullback D.f c from e) ≫ pullback.fst D.f c)
    f_nat := fun g e => by
      rw [← B.f_nat]
      simp only [Category.assoc]
    f_u := fun e e' h => B.f_u _ _ _
    U := a ⁻¹ᵁ B.U
    U_eq := by
      rw [range_pb hb]
      change a ⁻¹' (B.U : Set Z) = _
      rw [B.U_eq, Set.preimage_compl]
    iso := iso_pb hc B.U B.iso
    unit := fun {V} e he => by
      apply B.unit
      have : ((show V ⟶ pullback D.f c from e) ≫ pullback.fst D.f c) ≫ D.f ≫ π = (e ≫ (D.pb c).f ≫ π') ≫ a := by
        have h1 : pullback.fst D.f c ≫ D.f = pullback.snd D.f c ≫ c := pullback.condition
        simp only [Category.assoc]
        rw [reassoc_of% h1, hc.w]
        rfl
      rw [this]
      exact he
    loc := loc_pb D c B.loc
    ι := B.ι
    fin := B.fin
    V := fun α => a ⁻¹ᵁ B.V α
    cover := by
      intro w _
      have h1 : b w ∈ i ⁻¹ᵁ (⨆ α, B.V α) := B.cover trivial
      obtain ⟨α, h2⟩ := Opens.mem_iSup.1 h1
      have h3 : a (i' w) = i (b w) := by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hb.w]
      refine Opens.mem_iSup.2 ⟨α, ?_⟩
      change a (i' w) ∈ B.V α
      rw [h3]
      exact h2
    c := fun α => chartPb φ hq hb hc hcl (B.c α)
    σ := fun α k => secPb D c ((B.c α).C k) (B.σ α k) (B.σ_f α k)
    σ_f := fun α k => secPb_f D c _ _ _
    f_σ := fun α k => by
      refine (congrArg B.f (secPb_fst D c _ _ _)).trans ?_
      rw [B.f_nat, B.f_σ]
      exact eqn_pb hc _ _ _ _ _ }⟩
end UpperTheory.Gal.KunnethLefschetz.G
