-- Prove2me | Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T19:14:48.810691+00:00
-- url     : https://prove2.me/theorems/d918e77f-5582-55c2-bc97-a91ff84f9ca7
-- title:
--   Is First Chern Class In Family
-- statement:
--   Definitions and structural lemmas for Is First Chern Class In Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/IsFirstChernClassInFamily.lean

import Mathlib
import Definitions.hex_67.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsEtaleFirstChernUntwisted
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Theorems.hex_7c.hex_17.Thm_CrystallineSemistableComparison_PAlg_galBase_cris
import Theorems.hex_a9.hex_c1.Thm_CrystallineSemistableComparison_SH_idc
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_72.hex_6e.Thm_GlobalTheory_LogCris_Thick_i_mem
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_ba.hex_fc.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_smul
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris GroundTheory.PAdicHodge Formalism.Per6
universe w w' v u v' u'
namespace CrystallineSemistableComparison.HT
open CH PAlg
section Gen
variable {R R' : Type} [CommRing R] [CommRing R'] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'} {σ : R →+* R'}
def subMor (m : Mor F F' σ) (S : SubF F) (S' : SubF F') (h : ∀ T x, x ∈ S.S (m.G.obj T) → m.τ T x ∈ S'.S T) : Mor S.fn S'.fn σ where
  G := m.G
  τ T := { toFun := fun x => ⟨m.τ T (show S.S _ from x).1, h T _ (show S.S _ from x).2⟩
           map_add' := fun x y => Subtype.ext (map_add (m.τ T) _ _)
           map_smul' := fun r x => Subtype.ext (LinearMap.map_smulₛₗ (m.τ T) _ _) }
  nat φ x := Subtype.ext (m.nat φ _)
def mulTo (c : R) (S : SubF F) (h : ∀ (T : C) (x : F.obj T), c • x ∈ S.S T) : Mor F S.fn (RingHom.id R) where
  G := 𝟭 C
  τ T := { toFun := fun x => ⟨c • x, h T x⟩
           map_add' := fun x y => Subtype.ext (smul_add _ _ _)
           map_smul' := fun r x => Subtype.ext (smul_comm _ _ _) }
  nat φ x := Subtype.ext (map_smul (F.map φ).hom c x).symm
def mulSub (c : R) (S S' : SubF F) (h : ∀ (T : C) (x : F.obj T), x ∈ S.S T → c • x ∈ S'.S T) : Mor S.fn S'.fn (RingHom.id R) where
  G := 𝟭 C
  τ T := { toFun := fun x => ⟨c • (show S.S _ from x).1, h T _ (show S.S _ from x).2⟩
           map_add' := fun x y => Subtype.ext (smul_add _ _ _)
           map_smul' := fun r x => Subtype.ext (smul_comm _ _ _) }
  nat φ x := Subtype.ext (map_smul (F.map φ).hom c _).symm
def subPair {A : C ⥤ CommAlgCat.{w} R} (S S' S'' : SubF (modF A))
    (h : ∀ (T : C) (x y : A.obj T), x ∈ S.S T → y ∈ S'.S T → x * y ∈ S''.S T) : Pairing S.fn S'.fn S''.fn where
  μ T := LinearMap.mk₂ R (fun (x : S.S T) (y : S'.S T) => (⟨(show A.obj T from x.1) * (show A.obj T from y.1), h T _ _ x.2 y.2⟩ : S''.S T))
    (fun _ _ _ => Subtype.ext (add_mul (R := A.obj T) _ _ _)) (fun r x y => Subtype.ext (smul_mul_assoc (β := A.obj T) r _ _))
    (fun _ _ _ => Subtype.ext (mul_add (R := A.obj T) _ _ _)) (fun r x y => Subtype.ext (mul_smul_comm (β := A.obj T) r _ _))
  nat φ x y := Subtype.ext (map_mul (A.map φ).hom _ _).symm
end Gen
theorem pow_mem_pdP {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {z : B} (hz : z ∈ J) (k : ℕ) : z ^ k ∈ Pb.pdP δ k := by
  induction k with
  | zero => exact Ideal.subset_span ⟨[], by simp, by simp, by simp⟩
  | succ k ih =>
    rw [pow_succ]
    exact dividedPowerFiltration_mul δ k 1 ih (Ideal.subset_span ⟨[(1, z)], by simpa using hz, by simp, by simp [δ.dpow_one hz]⟩)
theorem dividedPowerFiltration_pow_mul {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {z x : B} (hz : z ∈ J) {r k r' : ℕ} (h : r + k = r')
    (hx : x ∈ Pb.pdP δ r) : z ^ k * x ∈ Pb.pdP δ r' := by
  rw [mul_comm, ← h]; exact dividedPowerFiltration_mul δ r k hx (pow_mem_pdP δ hz k)
section Pd
variable {b : Base} (L : b.Fun) {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)
def pdOm {L : b.Fun} {c : Λ →+* b.R} {b' : Base} {L' : b'.Fun} {σ : b.R →+* b'.R} (m : GlobalTheory.LogCris.Mor L L' σ) {Λ' : Type} [CommRing Λ']
    {c' : Λ' →+* b'.R} (σ₀ : Λ →+* Λ') (h : ∀ a, σ (c a) = c' (σ₀ a)) (r : ℕ) : CH.Mor (B.pdS L c r).fn (B.pdS L' c' r).fn σ₀ :=
  subMor (B.omMor m σ₀ h) (B.pdS L c r) (B.pdS L' c' r) fun _ _ hx => hx
def pdPair {r r' s : ℕ} (h : r + r' = s) : Pairing (B.pdS L c r).fn (B.pdS L c r').fn (B.pdS L c s).fn :=
  subPair (A := B.OA L c) (B.pdS L c r) (B.pdS L c r') (B.pdS L c s) fun T _ _ hx hy => h ▸ dividedPowerFiltration_mul T.δ r r' hx hy
def pdOne : H (B.pdS L c 0).fn 0 :=
  (mulTo 1 (B.pdS L c 0) fun T x => show (_ : T.B) ∈ T.pdPow 0 from T.pdPow_zero ▸ trivial).pull 0 (CH.oneH (B.OA L c))
def pdSh {t : Λ} (ht : c t ∈ b.I) {r r' : ℕ} (k : ℕ) (h : r + k = r') : CH.Mor (B.pdS L c r).fn (B.pdS L c r').fn (RingHom.id Λ) :=
  mulSub (t ^ k) (B.pdS L c r) (B.pdS L c r') fun T x hx => by
    have := dividedPowerFiltration_pow_mul T.δ (T.i_mem ht) h hx
    rw [← map_pow, ← map_pow] at this
    exact this
end Pd
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (l) in

def TFil : Prop := ∀ (A : PAlg l) (n : ℕ), A.cris n (tA l) ∈ B.JJ false A n
def TT (P : PAlg l ⥤ Type) (r n : ℕ) : SubF (modF (AcrEl P n)) where
  S T := { carrier := {x | (show T.1.obj.Acr n from x) ∈ Pb.pdP (B.DD false T.1.obj n) r}
           add_mem' := fun hx hy => (Pb.pdP (B.DD false T.1.obj n) r).add_mem hx hy
           zero_mem' := (Pb.pdP (B.DD false T.1.obj n) r).zero_mem
           smul_mem' := fun a _ hx => (Pb.pdP (B.DD false T.1.obj n) r).mul_mem_left (T.1.obj.cris n a) hx }
  map_mem φ _ hx := Pb.dividedPowerFiltration_map (B.dd_map false φ.1.hom n) r hx
theorem mem_TT {P : PAlg l ⥤ Type} {r n : ℕ} {T : El P} {x : T.1.obj.Acr n} :
    x ∈ (TT P r n).S T ↔ x ∈ Pb.pdP (B.DD false T.1.obj n) r := Iff.rfl
theorem mem_pdS {b : Base} {L : b.Fun} {Λ : Type} [CommRing Λ] {c : Λ →+* b.R} {r : ℕ} {T : Thick L} {x : T.B} :
    x ∈ (B.pdS L c r).S T ↔ x ∈ Pb.pdP T.δ r := Iff.rfl
def βMorF {O : Type} [CommRing O] (F : B.Fn O) (κ : O →+* OC l) (r n : ℕ) :
    CH.Mor (B.pdS (B.Lc F κ false n) ((base l).cris n) r).fn (TT (F.pt κ) r n).fn (RingHom.id _) :=
  subMor (B.βMor F κ false n) _ _ fun T x hx =>
    mem_TT.2 ((mem_pdS (T := B.gObj F κ false n ((B.jE _).obj T))).1 hx)
def tMor (ht : TFil l) (P : PAlg l ⥤ Type) (r n : ℕ) : CH.Mor (modF (AcrEl P n)) (TT P r n).fn (RingHom.id _) :=
  mulTo (tA l ^ r) (TT P r n) fun T (x : T.1.obj.Acr n) => mem_TT.2 (by
    have := Ideal.mul_mem_right x _ (pow_mem_pdP (B.DD false T.1.obj n) (ht T.1.obj n) r)
    rw [← map_pow] at this
    exact this)
abbrev SS (M : Model l K) (r n : ℕ) : SubF (B.OM (M.L false n) ((base l).cris n)) := B.pdS (M.L false n) ((base l).cris n) r
abbrev SH (M : Model l K) (r n j : ℕ) : Type 1 := H (SS M r n).fn j
def Fam (M : Model l K) (r j : ℕ) : Type 1 := ∀ n, SH M r n j
instance (M : Model l K) (r j : ℕ) : AddCommGroup (Fam M r j) := Pi.addCommGroup
instance (M : Model l K) (r j : ℕ) : Module (Acris l) (Fam M r j) := Pi.module _ _ _
def redS (M : Model l K) (r n j : ℕ) : SH M r (n + 1) j →ₗ[Acris l] SH M r n j :=
  (pdOm (CrystallineSemistableComparison.SH.redM (B.schFn M.p) (okToOC l K) false n) (RingHom.id _) (B.red_cris _ n.le_succ) r).pull j
def Comp {M : Model l K} {r j : ℕ} (x : Fam M r j) : Prop := ∀ n, redS M r n j (x (n + 1)) = x n
def galS {M : Model l K} {r j : ℕ} (σ : K.fixingSubgroup) (x : Fam M r j) : Fam M r j := fun n =>
  (pdOm (CrystallineSemistableComparison.SH.galM (B.schFn M.p) (okToOC l K) (IntermediateField.fixingSubgroupEquiv K σ) (galOC_okToOC _) false n)
    (ACris.galCris (IntermediateField.fixingSubgroupEquiv K σ)) (galBase_cris _ n) r).pull j (x n)
def pullS {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) {r j : ℕ} (x : Fam N r j) : Fam M r j := fun n =>
  (pdOm (CrystallineSemistableComparison.SH.pullM (okToOC l K) (B.schMap u hu) false n) (RingHom.id _) (CrystallineSemistableComparison.SH.idc _) r).pull j (x n)
def cupS {M : Model l K} {r r' s i j : ℕ} (h : r + r' = s) (x : Fam M r i) (y : Fam M r' j) : Fam M s (i + j) := fun n =>
  (pdPair (M.L false n) ((base l).cris n) h).cup rfl (x n) (y n)
def oneS (M : Model l K) : Fam M 0 0 := fun n => pdOne (M.L false n) ((base l).cris n)
variable (ht : TFil l)
def shS {M : Model l K} {r r' j : ℕ} (k : ℕ) (h : r + k = r') (x : Fam M r j) : Fam M r' j := fun n =>
  (pdSh (M.L false n) ((base l).cris n) (ht (base l) n) k h).pull j (x n)
def IsFirstChernClassInFamily {M : Model l K} (D : E.LineData M.X) (x : Fam M 1 2) : Prop :=
  ∀ (n : ℕ) (C : Type 1) [Category.{0} C] (G : C ⥤ Thick (M.L false n))
    (Λ : B.CLift (q := M.p) (b := B.bs l false n) (ht := rfl) (κ := B.κb (okToOC l K) false n) G D),
    ∃ (z : Cn (G ⋙ (SS M 1 n).fn) 2) (hz : d _ 2 z = 0),
      (∀ s, (show (SS M 1 n).S _ from z s).1 = Λ.coc ((base l).cris n) (l * n) s) ∧
      (cx _).cls z hz = (Mor.restrict (SS M 1 n).fn G).pull 2 (x n)
def IsLift (e : E.EtFam l K) {M : Model l K} (r : ℕ) {j : ℕ} (v : M.T j) (x : Fam M r j) : Prop :=
  Comp x ∧ ∀ n, (βMorF (B.schFn M.p) (okToOC l K) r n).pull j (x n) =
    (tMor ht ((B.schFn M.p).pt (okToOC l K)) r n).pull j (e M n j (v.lev n))
variable (l) in

def zA : ℤ_[l] →+* Acris l := (algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l)).comp (IsPerfectoidField.padicIntToWitt l)
variable (l) in

def θA : Acris l →+* ℂ_[l] := (θD l).comp (ACris.iota ℂ_[l] l)
structure Half1 (Lf : ∀ {M : Model l K} (r : ℕ) {j : ℕ}, M.T j → Fam M r j → Prop) : Prop where
  comp : ∀ {M : Model l K} {r j : ℕ} {v : M.T j} {x : Fam M r j}, Lf r v x → Comp x
  ex : ∀ M : Model l K, M.Sm → ∀ j, ∃ r, ∀ v : M.T j, ∃ x, Lf r v x
  uniq : ∀ M : Model l K, M.Sm → ∀ j, ∃ k, ∀ (r : ℕ) (v : M.T j) (x x' : Fam M r j), Lf r v x → Lf r v x' →
    shS ht k rfl x = shS ht k rfl x'
  add : ∀ {M : Model l K} {r j : ℕ} {v v' : M.T j} {x x' : Fam M r j}, Lf r v x → Lf r v' x' → Lf r (v + v') (x + x')
  smul : ∀ {M : Model l K} {r j : ℕ} {v : M.T j} {x : Fam M r j} (z : ℤ_[l]), Lf r v x → Lf r (z • v) (zA l z • x)
  sh : ∀ {M : Model l K} {r r' j : ℕ} {v : M.T j} {x : Fam M r j} (k : ℕ) (h : r + k = r'), Lf r v x → Lf r' v (shS ht k h x)
  gal : ∀ {M : Model l K} {r j : ℕ} {v : M.T j} {x : Fam M r j} (σ : K.fixingSubgroup), Lf r v x →
    Lf r (DeRhamTwist.Twist.chi0 l σ.1 ^ r • M.actT j σ v) (galS σ x)
  nat : ∀ {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) {r j : ℕ} {v : N.T j} {x : Fam N r j}, Lf r v x →
    Lf r (Model.pullT u hu j v) (pullS u hu x)
  cup : ∀ {M : Model l K} {r r' s i j : ℕ} (h : r + r' = s) {v : M.T i} {v' : M.T j} {w : M.T (i + j)} {x : Fam M r i}
    {x' : Fam M r' j}, M.CupT v v' w → Lf r v x → Lf r' v' x' → Lf s w (cupS h x x')
  one : ∀ (M : Model l K) (v : M.T 0), (∀ k, v.lev k = GlobalTheory.EtC.one (l ^ k) M.spc) → Lf 0 v (oneS M)
  first_chern_class_exists : ∀ (M : Model l K) (D : E.LineData M.X) (r : E.Roots l), ∃ v, IsEtaleFirstChernUntwisted r D v
  c1 : ∀ (M : Model l K) (D : E.LineData M.X), Etale D.f → sSup (Pb.𝒱D D) = ⊤ → ∀ (r : E.Roots l) (v : M.T 2), IsEtaleFirstChernUntwisted r D v →
    ∃ x, IsFirstChernClassInFamily D x ∧ Lf 1 v x
set_option maxHeartbeats 1000000 in

structure Half2 (γ : ∀ {M : Model l K} {r j : ℕ}, Fam M r j → ∀ a, Module.Dual K (Hdg M.q a j) →+ ℂ_[l]) : Prop where
  add : ∀ {M : Model l K}, M.Sm → ∀ {r j : ℕ} (x y : Fam M r j), Comp x → Comp y → ∀ a, γ (x + y) a = γ x a + γ y a
  lin : ∀ {M : Model l K}, M.Sm → ∀ {r j : ℕ} (c : Acris l) (x : Fam M r j), Comp x → ∀ a φ, γ (c • x) a φ = θA l c * γ x a φ
  lin' : ∀ {M : Model l K}, M.Sm → ∀ {r j : ℕ} (x : Fam M r j), Comp x → ∀ a (k : K) φ, γ x a (k • φ) = kC K k * γ x a φ
  sh : ∀ {M : Model l K}, M.Sm → ∀ {r r' j : ℕ} (k : ℕ) (h : r + k = r') (x : Fam M r j), Comp x → ∀ a, γ (shS ht k h x) a = γ x a
  gal : ∀ {M : Model l K}, M.Sm → ∀ {r j : ℕ} (σ : K.fixingSubgroup) (x : Fam M r j), Comp x → ∀ a φ,
    qC l (period_ring_base.χ σ.1) ^ a * γ (galS σ x) a φ = qC l (period_ring_base.χ σ.1) ^ r * period_ring_base.σC σ.1 (γ x a φ)
  nat : ∀ {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p), M.Sm → N.Sm → ∀ {r j : ℕ} (x : Fam N r j), Comp x → ∀ a φ,
    γ (pullS u hu x) a φ = γ x a (φ ∘ₗ pullH (Model.genMap u hu) (Model.genMap_q u hu) a j)
  cup : ∀ {M : Model l K}, M.Sm → ∀ {r r' s i j : ℕ} (h : r + r' = s) (x : Fam M r i) (y : Fam M r' j), Comp x → Comp y →
    ∀ {m m' : ℕ → ℕ} (b : ∀ a, Module.Basis (Fin (m a)) K (Hdg M.q a i)) (b' : ∀ a, Module.Basis (Fin (m' a)) K (Hdg M.q a j))
      (c : ℕ) (φ : Module.Dual K (Hdg M.q c (i + j))),
      γ (cupS h x y) c φ = ∑ p : (Finset.HasAntidiagonal.antidiagonal c : Finset (ℕ × ℕ)), ∑ s, ∑ s',
        γ x p.1.1 ((b p.1.1).coord s) * γ y p.1.2 ((b' p.1.2).coord s') *
          kC K (φ (cupH M.q (Finset.HasAntidiagonal.mem_antidiagonal.1 p.2) rfl (b p.1.1 s) (b' p.1.2 s')))
  one : ∀ {M : Model l K}, M.Sm → ∀ φ, γ (oneS M) 0 φ = kC K (φ (oneH M.q))
  c1 : ∀ {M : Model l K}, M.Sm → ∀ (D : E.LineData M.X), sSup (Pb.𝒱D D) = ⊤ → ∀ (x : Fam M 1 2) (c : Hdg M.q 1 2),
    Comp x → IsFirstChernClassInFamily D x → IsDlogFirstChernClass M.q (genD D) c → (∀ φ, γ x 1 φ = kC K (φ c)) ∧ ∀ a, a ≠ 1 → γ x a = 0
end CrystallineSemistableComparison.HT


