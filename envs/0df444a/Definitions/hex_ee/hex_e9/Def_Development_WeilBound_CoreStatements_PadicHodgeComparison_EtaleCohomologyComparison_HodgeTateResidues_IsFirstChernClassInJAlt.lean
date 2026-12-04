-- Prove2me | Definitions.hex_ee.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInJAlt
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInJAlt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T20:17:37.238932+00:00
-- url     : https://prove2.me/theorems/eee9e7ff-7558-5bd1-a87a-da9e777dddbf
-- title:
--   Is First Chern Class In JAlt
-- statement:
--   Definitions and structural lemmas for Is First Chern Class In JAlt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/IsFirstChernClassInJAlt.lean

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_af.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_JEqPdPow
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Theorems.hex_34.hex_2d.Thm_CrystallineSemistableComparison_RL_gr
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_72.hex_6e.Thm_GlobalTheory_LogCris_Thick_i_mem
import Theorems.hex_ea.hex_26.Thm_GlobalTheory_LogCris_Thick_pdPow_anti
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
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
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
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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
set_option genSizeOf false
set_option genInjectivity false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
universe v u
namespace CrystallineSemistableComparison.HT
open PAlg Pb
section Gen
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {Φ : PDF R C}
def idS (Φ : PDF R C) : SMor Φ Φ (RingHom.id R) where
  G := 𝟭 C
  ρ _ := RingHom.id _
  comm _ _ := rfl
  nat _ _ := rfl
  mem _ _ hx := hx
  dp _ _ _ _ := rfl
end Gen
theorem dividedPowerFiltration_red {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {B' : Type} [CommRing B'] (f : B →+* B')
    (hf : Function.Surjective f) (δ' : DividedPowers (J.map f)) (h : IsDPMorphism δ δ' f) (r : ℕ) : pdP δ' r ≤ (pdP δ r).map f := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨l, hl, hr, rfl⟩
  have key : ∀ l : List (ℕ × B'), (∀ q ∈ l, q.2 ∈ J.map f) → ∃ l' : List (ℕ × B), (∀ q ∈ l', q.2 ∈ J) ∧
      l'.map Prod.fst = l.map Prod.fst ∧ f (l'.map fun q => δ.dpow q.1 q.2).prod = (l.map fun q => δ'.dpow q.1 q.2).prod := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], by simp, rfl, by simp⟩
    | cons q l ih =>
      intro hl
      obtain ⟨l', h1, h2, h3⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ hf).1 (hl q List.mem_cons_self)
      refine ⟨(q.1, y) :: l', ?_, by simp [h2], ?_⟩
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        exacts [hy, h1 q' hq']
      · simp only [List.map_cons, List.prod_cons, map_mul, h3]
        rw [← e, h.2 y hy]
  obtain ⟨l', h1, h2, h3⟩ := key l hl
  rw [← h3]
  exact Ideal.mem_map_of_mem f (Ideal.subset_span ⟨l', h1, h2 ▸ hr, rfl⟩)
section Base
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
theorem fil_mul_le {t : b.R} (ht : t ∈ b.I) {k r r' : ℕ} (h : r' ≤ r + k) (T : Thick L) {x : T.B} (hx : x ∈ T.pdPow r) :
    T.i (t ^ k) * x ∈ T.pdPow r' := by
  rw [map_pow]
  exact T.pdPow_anti h (dividedPowerFiltration_pow_mul T.δ (T.i_mem ht) rfl hx)
theorem grOkQ {a a' c : ℕ} (h : a + a' = c) :
    MulOk (sFil Q a) (sFil Q ((a : ℤ) + 1)) (sFil Q a') (sFil Q ((a' : ℤ) + 1)) (sFil Q c) (sFil Q ((c : ℤ) + 1)) :=
  ⟨fun T _ _ => (grOk L h).aa T.obj, fun T _ _ => (grOk L h).ab T.obj, fun T _ _ => (grOk L h).ba T.obj⟩
abbrev HG (r j : ℕ) : Type 1 := HQ Q (r : ℤ) ((r : ℤ) + 1) j
def cupG {r r' s i j : ℕ} (h : r + r' = s) (x : HG Q r i) (y : HG Q r' j) : HG Q s (i + j) := (grOkQ Q h).pair.cup rfl x y
def shG {t : b.R} (ht : t ∈ b.I) {r r' : ℕ} (k : ℕ) (h : r + k = r') (j : ℕ) : HG Q r j →ₗ[b.R] HG Q r' j :=
  ((idS (sP Q)).sqC (t ^ k) (a := sFil Q r) (b := sFil Q ((r : ℤ) + 1)) (a' := sFil Q r') (b' := sFil Q ((r' : ℤ) + 1))
    (fun T _ hx => fil_mul_le ht (r := r) (r' := r') (by omega) T.obj hx)
    fun T _ hx => fil_mul_le ht (r := r + 1) (r' := r' + 1) (by omega) T.obj hx).pull j
abbrev HGm (c : b.R) (r j : ℕ) : Type 1 := CH.H (sq (stdI Q (some (r : ℤ)) c) (stdI Q (some ((r : ℤ) + 1)) c)) j
def redG' (c : b.R) (r j : ℕ) : HG Q r j →ₗ[b.R] HGm Q c r j :=
  (sqLe (a := sFil Q r) (b := sFil Q ((r : ℤ) + 1)) (a' := stdI Q (some (r : ℤ)) c) (b' := stdI Q (some ((r : ℤ) + 1)) c)
    (fun _ => le_sup_left) fun _ => le_sup_left).pull j
def trG (c : b.R) (n r j : ℕ) : HGm Q (c ^ (n + 1)) r j →ₗ[b.R] HGm Q (c ^ n) r j :=
  (sqLe (stdI_le Q (some (r : ℤ)) c n) (stdI_le Q (some ((r : ℤ) + 1)) c n)).pull j
end Base
section Rat
variable {K B : Type} [CommRing K] [CommRing B] [Algebra K B] {I : Ideal B} (γ : DividedPowers I) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K)) (Q : ObjectProperty (Thick (nlFun γ 0 X q (κA K I))))
def kS : SMor (thP (smFun X q)) (sP Q) (algebraMap K B) where
  G := Q.ι ⋙ ((nmO γ q).mor 0).functor
  ρ T := RingHom.id _
  comm _ _ := rfl
  nat _ _ := rfl
  mem _ _ hx := hx
  dp _ _ _ _ := rfl
def muG {t : B} (ht : t ∈ I) (a r j : ℕ) : Hdg q a j →ₛₗ[algebraMap K B] HG Q r j :=
  ((kS γ q Q).sqC (t ^ (r - a)) (a := thFil _ (a : ℤ)) (b := thFil _ ((a : ℤ) + 1)) (a' := sFil Q r) (b' := sFil Q ((r : ℤ) + 1))
    (fun T _ hx => fil_mul_le (b := nlBase B I γ 0) ht (r := a) (r' := r) (by omega) T.obj hx)
    fun T _ hx => fil_mul_le (b := nlBase B I γ 0) ht (r := a + 1) (r' := r + 1) (by omega) T.obj hx).pull j
variable {E : Type} [CommRing E] (θ : B →+* E)
structure IsCo {t : B} (ht : t ∈ I) (r j : ℕ) (co : HG Q r j →+ ∀ a, Module.Dual K (Hdg q a j) →+ E) : Prop where
  smul : ∀ (b : B) w a φ, co (b • w) a φ = θ b * co w a φ
  lin : ∀ w a (k : K) φ, co w a (k • φ) = θ (algebraMap K B k) * co w a φ
  same : ∀ a ≤ r, ∀ y φ, co (muG γ q Q ht a r j y) a φ = θ (algebraMap K B (φ y))
  diff : ∀ a a', a ≠ a' → ∀ y, co (muG γ q Q ht a' r j y) a = 0
  big : ∀ a, r < a → ∀ w, co w a = 0
def Spans {t : B} (ht : t ∈ I) (r j : ℕ) : Prop :=
  Submodule.span B {w : HG Q r j | ∃ a ≤ r, ∃ y, w = muG γ q Q ht a r j y} = ⊤
end Rat
section Red
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {I : Ideal A} {γ : DividedPowers I}
  {R : Type} [CommRing R] {I' : Ideal R} {γ' : DividedPowers I'} {κ' : O →+* R ⧸ I'} {l n : ℕ}
  {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (s : ℕ) (𝒱 : Set X.Opens) (d : RedIn γ' κ' γ l n)
  {Λ : Type} [CommRing Λ] (c : Λ →+* R) (lam : Λ →+* A) (hc : ∀ a, d.ρ (c a) = Ideal.Quotient.mk _ (lam a))
theorem red_mem (r : ℕ) (T : (TS γ q l s 𝒱).FullSubcategory) (x : T.obj.B ⧸ lnT T.obj l n) (hx : x ∈ pdP (redδ T.obj T.property.1 n) r) :
    Ideal.Quotient.factor (ln_le q s 𝒱 (some ((r : ℤ) + 1)) T) x ∈
      ((stdI (TS γ q l s 𝒱) (some (r : ℤ)) ((l : A) ^ n)).S T).map (Ideal.Quotient.mk _) := by
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
    (dividedPowerFiltration_red T.obj.δ _ Ideal.Quotient.mk_surjective _ (redδ_dp T.obj T.property.1 n) r hx)
  exact Ideal.mem_map_of_mem (Ideal.Quotient.mk _) (Ideal.mem_sup_left hy)
def redSub (r : ℕ) : CH.Mor (B.pdS (nlFun γ' l X q κ') c r).fn
    (sq (stdI (TS γ q l s 𝒱) (some (r : ℤ)) ((l : A) ^ n)) (stdI (TS γ q l s 𝒱) (some ((r : ℤ) + 1)) ((l : A) ^ n))) lam where
  G := redG q s d 𝒱
  τ T :=
    { toFun := fun x => ⟨((redMor q s d 𝒱 c lam hc (some ((r : ℤ) + 1))).τ T (Subtype.val x)).1,
        red_mem q s 𝒱 r T (Subtype.val x) ((mem_pdS (T := redObj T.obj d T.property.1)).1 (Subtype.property x))⟩
      map_add' := fun x y => by
        have h := congrArg Subtype.val (map_add ((redMor q s d 𝒱 c lam hc (some ((r : ℤ) + 1))).τ T) (Subtype.val x) (Subtype.val y))
        exact Subtype.ext h
      map_smul' := fun a x => by
        have h := congrArg Subtype.val
          (LinearMap.map_smulₛₗ ((redMor q s d 𝒱 c lam hc (some ((r : ℤ) + 1))).τ T) a (Subtype.val x))
        exact Subtype.ext h }
  nat φ x := by
    have h := congrArg Subtype.val ((redMor q s d 𝒱 c lam hc (some ((r : ℤ) + 1))).nat φ (Subtype.val x))
    exact Subtype.ext h
end Red
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (l K) in

structure CB : Type 1 where
  Λ : Type
  [ring : CommRing Λ]
  R : ℕ → Type
  [ringR : ∀ n, CommRing (R n)]
  I : ∀ n, Ideal (R n)
  γ : ∀ n, DividedPowers (I n)
  κ : ∀ n, OK l K →+* R n ⧸ I n
  c : ∀ n, Λ →+* R n
  c_surj : ∀ n, Function.Surjective (c n)
  t : Λ
  ht : ∀ n, c n t ∈ I n
  θ : Λ →+* ℂ_[l]
  rd : ∀ n, R (n + 1) →+* R n
  rd_dp : ∀ n, IsDPMorphism (γ (n + 1)) (γ n) (rd n)
  rd_κ : ∀ n, (Ideal.quotientMap _ (rd n) (Ideal.map_le_iff_le_comap.1 (rd_dp n).1)).comp (κ (n + 1)) = κ n
  rd_c : ∀ n a, rd n (c (n + 1) a) = c n a
attribute [instance] CB.ring CB.ringR
namespace CB
variable (Y : CB l K)
abbrev bs (n : ℕ) : Base := nlBase (Y.R n) (Y.I n) (Y.γ n) l
abbrev L (M : Model l K) (n : ℕ) : (Y.bs n).Fun := (B.schFn M.p).cr (Y.bs n) rfl (Y.κ n)
abbrev SS (M : Model l K) (r n : ℕ) : CH.SubF (B.OM (Y.L M n) (Y.c n)) := B.pdS (Y.L M n) (Y.c n) r
def Fam (M : Model l K) (r j : ℕ) : Type 1 := ∀ n, CH.H (Y.SS M r n).fn j
instance (M : Model l K) (r j : ℕ) : AddCommGroup (Y.Fam M r j) := Pi.addCommGroup
instance (M : Model l K) (r j : ℕ) : Module Y.Λ (Y.Fam M r j) := Pi.module _ _ _
def redM (M : Model l K) (n : ℕ) : GlobalTheory.LogCris.Mor (Y.L M (n + 1)) (Y.L M n) (Y.rd n) :=
  B.crMor (F := B.schFn M.p) (F' := B.schFn M.p) (b := Y.bs (n + 1)) (b' := Y.bs n) (ht := rfl) (ht' := rfl) (Y.rd n) rfl
    (Y.rd_dp n) (B.basePt _ _ (Y.rd_κ n)) fun _ _ _ => rfl
variable {Y} {M : Model l K}
def Comp {r j : ℕ} (x : Y.Fam M r j) : Prop := ∀ n, (pdOm (Y.redM M n) (RingHom.id _) (Y.rd_c n) r).pull j (x (n + 1)) = x n
def cupS {r r' s i j : ℕ} (h : r + r' = s) (x : Y.Fam M r i) (y : Y.Fam M r' j) : Y.Fam M s (i + j) := fun n =>
  (pdPair (Y.L M n) (Y.c n) h).cup rfl (x n) (y n)
variable (Y M) in

def oneS : Y.Fam M 0 0 := fun n => pdOne (Y.L M n) (Y.c n)
def shS {r r' j : ℕ} (k : ℕ) (h : r + k = r') (x : Y.Fam M r j) : Y.Fam M r' j := fun n =>
  (pdSh (Y.L M n) (Y.c n) (Y.ht n) k h).pull j (x n)
def IsFirstChernClassInFamily (D : E.LineData M.X) (x : Y.Fam M 1 2) : Prop :=
  ∀ (n : ℕ) (C : Type 1) [Category.{0} C] (G : C ⥤ Thick (Y.L M n))
    (Λ : B.CLift (q := M.p) (b := Y.bs n) (ht := rfl) (κ := Y.κ n) G D),
    ∃ (z : CH.Cn (G ⋙ (Y.SS M 1 n).fn) 2) (hz : CH.d _ 2 z = 0),
      (∀ s, (show (Y.SS M 1 n).S _ from z s).1 = Λ.coc (Y.c n) (l * n) s) ∧
      (CH.cx _).cls z hz = (CH.Mor.restrict (Y.SS M 1 n).fn G).pull 2 (x n)
end CB
structure Lv (Y : CB l K) (m : ℕ) where
  B : Type
  [bring : CommRing B]
  [balg : Algebra K B]
  IB : Ideal B
  γB : DividedPowers IB
  θ : B →+* ℂ_[l]
  A : Type
  [aring : CommRing A]
  [aalg : Algebra (OK l K) A]
  I : Ideal A
  γ : DividedPowers I
  ι : A →+* B
  lam : Y.Λ →+* A
  d : ∀ n, RedIn (O := OK l K) (Y.γ n) (Y.κ n) γ l n
  d_lam : ∀ n c, (d n).ρ (Y.c n c) = Ideal.Quotient.mk _ (lam c)
  lat : LatBase γ l m
  ι_dp : IsDPMorphism γ γB ι
  ι_O : ∀ a : OK l K, ι (algebraMap (OK l K) A a) = algebraMap K B (a : K)
  t_mem : lam Y.t ∈ I
  θ_K : ∀ k : K, θ (algebraMap K B k) = kC K k
  θ_lam : ∀ c, θ (ι (lam c)) = Y.θ c
  ker_θ : RingHom.ker θ = IB
  pdB : ∀ r, pdP γB r = Ideal.span {ι (lam Y.t) ^ r}
  nil : ι (lam Y.t) ^ m = 0
  gr : ∀ i < m, ∀ x : B, x * ι (lam Y.t) ^ i ∈ Ideal.span {ι (lam Y.t) ^ (i + 1)} → x ∈ IB
attribute [instance] Lv.bring Lv.balg Lv.aring Lv.aalg
namespace Lv
variable {Y : CB l K} {m : ℕ} (L : Lv Y m) (M : Model l K)
abbrev tB : L.B := L.ι (L.lam Y.t)
theorem tB_mem : L.tB ∈ L.IB := L.ι_dp.1 (Ideal.mem_map_of_mem _ L.t_mem)
abbrev QA : ObjectProperty (Thick (nlFun L.γ 0 M.X M.p (κA (OK l K) L.I))) := TS L.γ M.p l m {⊤}
abbrev QB : ObjectProperty (Thick (nlFun L.γB 0 M.gen M.q (κA K L.IB))) := TS L.γB M.q 1 m {⊤}
def rS (r n : ℕ) : CH.Mor (Y.SS M r n).fn
    (sq (stdI (L.QA M) (some (r : ℤ)) ((l : L.A) ^ n)) (stdI (L.QA M) (some ((r : ℤ) + 1)) ((l : L.A) ^ n))) L.lam :=
  redSub M.p m {⊤} (L.d n) (Y.c n) L.lam (L.d_lam n) r
def nmB : NMor L.γ M.p (κA (OK l K) L.I) L.γB M.q (κA K L.IB) L.ι where
  hI := L.ι_dp
  u := pullback.fst _ _
  g := (OK l K).subtype
  hu := pullback.condition
  hκ a r h := by
    have h1 := L.ι_dp.1 (Ideal.mem_map_of_mem L.ι (Ideal.Quotient.eq.1 h))
    rw [map_sub, L.ι_O] at h1
    exact Ideal.Quotient.eq.2 h1
theorem nmB_mem (T : Thick (nlFun L.γB 0 M.gen M.q (κA K L.IB))) (h : L.QB M T) : L.QA M (((L.nmB M).mor 0).obj T) := by
  refine ⟨⟨h.1.1, fun r x hx => ?_⟩, ⊤, rfl, le_rfl⟩
  have hu : IsUnit (l : T.B) := by
    have := ((isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) : IsUnit (l : K)).map (algebraMap K L.B)).map T.i
    rwa [map_natCast, map_natCast] at this
  exact (Ideal.unit_mul_mem_iff_mem _ hu).1 hx
def bG (r j : ℕ) : HG (L.QA M) r j →ₛₗ[L.ι] HG (L.QB M) r j :=
  (((L.nmB M).smor _ _ (L.nmB_mem M)).sq (a := sFil _ r) (b := sFil _ ((r : ℤ) + 1)) (a' := sFil _ r) (b' := sFil _ ((r : ℤ) + 1))
    (fun _ _ hx => hx) fun _ _ hx => hx).pull j
abbrev μ (a r j : ℕ) : Hdg M.q a j →ₛₗ[algebraMap K L.B] HG (L.QB M) r j := muG L.γB M.q (L.QB M) L.tB_mem a r j
variable {M}
def Lifts {r j : ℕ} (e : ℕ) (z : HG (L.QA M) r j) (x : Y.Fam M r j) : Prop :=
  ∀ n, redG' (L.QA M) ((l : L.A) ^ n) r j z = (l : L.A) ^ e • (L.rS M r n).pull j (x n)
def Rho {r j : ℕ} (x : Y.Fam M r j) (w : HG (L.QB M) r j) : Prop := ∃ e z, L.Lifts e z x ∧ (l : L.B) ^ e • w = L.bG M r j z
end Lv
structure LHom {Y : CB l K} {m m' : ℕ} (L : Lv Y m) (L' : Lv Y m') (sΛ : Y.Λ →+* Y.Λ)
    (sn : ∀ n, Y.R n →+* Y.R n) (sC : ℂ_[l] →+* ℂ_[l]) (c : ℂ_[l]) where
  le : m' ≤ m
  sA : L.A →+* L'.A
  sB : L.B →+* L'.B
  dpA : IsDPMorphism L.γ L'.γ sA
  dpB : IsDPMorphism L.γB L'.γB sB
  oA : ∀ a : OK l K, sA (algebraMap _ _ a) = algebraMap _ _ a
  oB : ∀ k : K, sB (algebraMap _ _ k) = algebraMap _ _ k
  ι : ∀ a, sB (L.ι a) = L'.ι (sA a)
  lam : ∀ x, sA (L.lam x) = L'.lam (sΛ x)
  cris : ∀ n x, sn n (Y.c n x) = Y.c n (sΛ x)
  θ : ∀ b, L'.θ (sB b) = sC (L.θ b)
  cB : L'.B
  t : sB L.tB = cB * L'.tB
  θc : L'.θ cB = c
namespace LHom
variable {Y : CB l K} {m m' : ℕ} {L : Lv Y m} {L' : Lv Y m'} {sΛ : Y.Λ →+* Y.Λ} {sn : ∀ n, Y.R n →+* Y.R n}
  {sC : ℂ_[l] →+* ℂ_[l]} {c : ℂ_[l]} (h : LHom L L' sΛ sn sC c) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p)
def nmW : NMor L.γB N.q (κA K L.IB) L'.γB M.q (κA K L'.IB) h.sB where
  hI := h.dpB
  u := Model.genMap u hu
  g := RingHom.id K
  hu := by simpa using Model.genMap_q u hu
  hκ a r e := by
    have h1 := h.dpB.1 (Ideal.mem_map_of_mem h.sB (Ideal.Quotient.eq.1 e))
    rw [map_sub, h.oB] at h1
    exact Ideal.Quotient.eq.2 h1
theorem nmW_mem (T : Thick (nlFun L'.γB 0 M.gen M.q (κA K L'.IB))) (hT : L'.QB M T) : L.QB N (((h.nmW u hu).mor 0).obj T) :=
  ⟨⟨le_bot_iff.1 (le_trans (T.pdPow_anti h.le) hT.1.1.le), hT.1.2⟩, ⊤, rfl, le_rfl⟩
def fW (r j : ℕ) : HG (L.QB N) r j →ₛₗ[h.sB] HG (L'.QB M) r j :=
  (((h.nmW u hu).smor _ _ (h.nmW_mem u hu)).sq (a := sFil _ r) (b := sFil _ ((r : ℤ) + 1)) (a' := sFil _ r)
    (b' := sFil _ ((r : ℤ) + 1)) (fun _ _ hx => hx) fun _ _ hx => hx).pull j
end LHom
structure LvSys (Y : CB l K) {Γ : Type} (sΛ : Γ → Y.Λ →+* Y.Λ) (sn : Γ → ∀ n, Y.R n →+* Y.R n) (sC : Γ → ℂ_[l] →+* ℂ_[l])
    (c : Γ → ℂ_[l]) where
  L : ∀ m, Lv Y (m + 1)
  dn : ∀ m, LHom (L (m + 1)) (L m) (RingHom.id _) (fun _ => RingHom.id _) (RingHom.id _) 1
  gal : ∀ (m : ℕ) (σ : Γ), LHom (L m) (L m) (sΛ σ) (sn σ) (sC σ) (c σ)
end CrystallineSemistableComparison.HT


