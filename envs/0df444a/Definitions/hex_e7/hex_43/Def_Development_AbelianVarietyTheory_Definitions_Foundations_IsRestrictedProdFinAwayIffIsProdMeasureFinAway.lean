-- Prove2me | Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:30:28.853924+00:00
-- url     : https://prove2.me/theorems/e7437477-b6e0-517d-9e38-c9da4de774c5
-- title:
--   Is Restricted Prod Fin Away Iff Is Prod Measure Fin Away
-- statement:
--   Definitions and structural lemmas for Is Restricted Prod Fin Away Iff Is Prod Measure Fin Away, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsRestrictedProdFinAwayIffIsProdMeasureFinAway.lean

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_0e.hex_47.Thm_GlobalTheory_AdelicU_atAwayEquiv_symm_apply
import Theorems.hex_42.hex_eb.Thm_GlobalTheory_AdelicU_continuous_projArch
import Theorems.hex_60.hex_4c.Thm_GlobalTheory_AdelicU_continuous_projFinLoc
import Theorems.hex_e9.hex_c3.Thm_GlobalTheory_AdelicU_eventually_proj_mem_stabLoc
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_f1.hex_ec.Thm_GlobalTheory_AdelicU_isClosed_finPts
import Theorems.hex_46.hex_40.Thm_GlobalTheory_AdelicU_isCompact_levelOffFin
import Theorems.hex_fc.hex_69.Thm_GlobalTheory_AdelicU_isCompact_of_ext
import Theorems.hex_ba.hex_0c.Thm_GlobalTheory_AdelicU_isCompact_stabLoc
import Theorems.hex_14.hex_d7.Thm_GlobalTheory_AdelicU_isOpen_levelOffFin_empty
import Theorems.hex_12.hex_bb.Thm_GlobalTheory_AdelicU_isOpen_levelOpen
import Theorems.hex_6c.hex_c5.Thm_GlobalTheory_AdelicU_isOpen_stabLoc
import Theorems.hex_94.hex_86.Thm_GlobalTheory_AdelicU_isRestrGroup_GAd
import Theorems.hex_ef.hex_7a.Thm_GlobalTheory_AdelicU_mem_finAwayPts
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_AdelicU_mem_levelOff
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_AdelicU_mem_levelOffFin
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_AdelicU_mem_levelOpen
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_GlobalTheory_AutFunCompare_continuous_ofFin
import Theorems.hex_78.hex_20.Thm_GlobalTheory_AutFunCompare_continuous_projFin
import Theorems.hex_d7.hex_71.Thm_GlobalTheory_AutFunCompare_projFin_ofFin
import Theorems.hex_ad.hex_4b.Thm_GlobalTheory_AutFunCompare_projInf_ofFin
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_91.hex_d1.Thm_GlobalTheory_RestrMeas_IsCylProd_measure_level
import Theorems.hex_94.hex_79.Thm_GlobalTheory_RestrMeas_IsHaarProdFin_prod_arch
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_05.hex_0b.Thm_GlobalTheory_RestrMeas_IsHaarProd_prod_away
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_93.hex_f6.Thm_GlobalTheory_RestrMeas_IsRestrGroup_existsUnique_isHaarProd
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct ENNReal NNReal
open NumberField IsDedekindDomain MeasureTheory MeasureTheory.Measure Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.RestrMeas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
instance locallyCompactSpace_finPts : LocallyCompactSpace (finPts σ J) := (isClosed_finPts σ J).locallyCompactSpace
def archFinEquiv : GAd σ J ≃ₜ* (∀ w, GArch σ J w) × GFin σ J where
  toFun g := (fun w => projArch σ J w g, projFin σ J g)
  invFun p := ofInf σ J (embArchPi σ J p.1) * ofFin σ J p.2
  left_inv g := GAd_ext σ J (fun w => by simp) fun v => by simp
  right_inv p := Prod.ext (funext fun w => by simp) (by simp)
  map_mul' g h := Prod.ext (funext fun w => by simp) (by simp)
  continuous_toFun := (continuous_pi (continuous_projArch σ J)).prodMk (continuous_projFin σ J)
  continuous_invFun := ((continuous_ofInf σ J).comp ((continuous_embArchPi σ J).comp continuous_fst)).mul
    ((continuous_ofFin σ J).comp continuous_snd)
theorem archFinEquiv_symm_apply (p : (∀ w, GArch σ J w) × GFin σ J) :
    (archFinEquiv σ J).symm p = ofInf σ J (embArchPi σ J p.1) * ofFin σ J p.2 := rfl
def finPtsEquiv : GFin σ J ≃ₜ* finPts σ J where
  toFun y := ⟨ofFin σ J y, mem_finPts.2 (projInf_ofFin σ J y)⟩
  invFun g := projFin σ J g
  left_inv := projFin_ofFin σ J
  right_inv g := Subtype.ext (ext_inf_fin σ J (by simp [mem_finPts.1 g.2]) (by simp))
  map_mul' g h := Subtype.ext (map_mul (ofFin σ J) g h)
  continuous_toFun := (continuous_ofFin σ J).subtype_mk _
  continuous_invFun := (continuous_projFin σ J).comp continuous_subtype_val
variable (L : Submodule (𝓞 E) (Fin n → E))
def IsRestrictedProd (μa : ∀ w, Measure (GArch σ J w)) (μf : ∀ v, Measure (GLoc σ J v)) (μ : Measure (GAd σ J)) :
    Prop := IsHaarProd (projArch σ J) (proj σ J) (stabLoc σ J L) μa μf μ
def IsRestrictedProdFin (μf : ∀ v, Measure (GLoc σ J v)) (μ : Measure (GFin σ J)) : Prop :=
  IsHaarProdFin (projFinLoc σ J) (stabLoc σ J L) μf μ
def IsRestrictedProdFinPts (μf : ∀ v, Measure (GLoc σ J v)) (μ : Measure (finPts σ J)) : Prop :=
  IsHaarProdFin (fun v => (proj σ J v).comp (finPts σ J).subtype) (stabLoc σ J L) μf μ
def IsRestrictedProdAway (S : Finset (HeightOneSpectrum (𝓞 F))) (μa : ∀ w, Measure (GArch σ J w))
    (μf : ∀ v : {v // v ∉ S}, Measure (GLoc σ J v)) (μ : Measure (awayPts σ J S)) : Prop :=
  IsHaarProd (fun w => (projArch σ J w).comp (awayPts σ J S).subtype)
    (fun v : {v // v ∉ S} => (proj σ J v).comp (awayPts σ J S).subtype) (fun v => stabLoc σ J L v) μa μf μ
def IsRestrictedProdFinAway (S : Finset (HeightOneSpectrum (𝓞 F)))
    (μf : ∀ v : {v // v ∉ S}, Measure (GLoc σ J v)) (μ : Measure (finAwayPts σ J S)) : Prop :=
  IsHaarProdFin (fun v : {v // v ∉ S} => (proj σ J v).comp (finAwayPts σ J S).subtype)
    (fun v => stabLoc σ J L v) μf μ
section Unfold
omit [NumberField E]
variable {σ J L} {S : Finset (HeightOneSpectrum (𝓞 F))} {μa : ∀ w, Measure (GArch σ J w)}
  {μf : ∀ v, Measure (GLoc σ J v)} {νf : ∀ v : {v // v ∉ S}, Measure (GLoc σ J v)}
theorem isRestrictedProd_iff {μ : Measure (GAd σ J)} : IsRestrictedProd σ J L μa μf μ ↔
    (∀ w, (μa w).IsHaarMeasure) ∧ (∀ v, (μf v).IsHaarMeasure) ∧ μ.IsHaarMeasure ∧
    (∀ᶠ v in cofinite, μf v (stabLoc σ J L v) = 1) ∧
    ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∉ S, μf v (stabLoc σ J L v) = 1) →
      ∀ (A : ∀ w, Set (GArch σ J w)) (B : ∀ v, Set (GLoc σ J v)),
        (∀ w, MeasurableSet (A w)) → (∀ v ∈ S, MeasurableSet (B v)) →
        μ {g | (∀ w, projArch σ J w g ∈ A w) ∧ (∀ v ∈ S, proj σ J v g ∈ B v) ∧
          ∀ v ∉ S, proj σ J v g ∈ stabLoc σ J L v} = (∏ w, μa w (A w)) * ∏ v ∈ S, μf v (B v) := Iff.rfl
theorem IsRestrictedProd.haar {μ : Measure (GAd σ J)} (h : IsRestrictedProd σ J L μa μf μ) : μ.IsHaarMeasure := (isRestrictedProd_iff.1 h).2.2.1
theorem IsRestrictedProd.isCylProd {μ : Measure (GAd σ J)} (h : IsRestrictedProd σ J L μa μf μ) :
    IsCylProd (fun w => projArch σ J w) (fun v => proj σ J v) (fun v => (stabLoc σ J L v : Set (GLoc σ J v)))
      μa μf μ := by
  unfold IsRestrictedProd IsHaarProd at h
  exact h.2.2.2
end Unfold
variable [Submodule.IsLattice E L]
theorem restrGroup_GFin : RestrMeas.IsRestrGroup (noArch (GFin σ J)) (projFinLoc σ J) (stabLoc σ J L) := by
  refine
    { continuous_pa := fun w => w.elim
      continuous_pf := continuous_projFinLoc σ J
      isOpen_K := isOpen_stabLoc σ J L
      isCompact_K := isCompact_stabLoc σ J L
      ext := fun _ _ _ h => GFin_ext σ J h
      eventually_mem := eventually_projFinLoc_mem_stabLoc σ J L
      exists_eq := fun _ y hy => ?_
      isOpen_level := ?_
      isCompact_level := fun _ _ => ?_ }
  · obtain ⟨g, hg, -⟩ := existsUnique_projFinLoc_eq σ J L y hy
    exact ⟨g, fun w => w.elim, hg⟩
  · have e : {x : GFin σ J | ∀ v, projFinLoc σ J v x ∈ stabLoc σ J L v} =
        (levelOffFin σ J L ∅ : Set (GFin σ J)) := by
      ext x
      simp [mem_levelOffFin]
    rw [e]
    exact isOpen_levelOffFin_empty σ J L
  · exact isCompact_of_ext (isCompact_levelOffFin σ J L ∅) fun x => by simp [mem_levelOffFin]
theorem restrGroup_GAd : RestrMeas.IsRestrGroup (projArch σ J) (proj σ J) (stabLoc σ J L) := by
  refine
    { continuous_pa := continuous_projArch σ J
      continuous_pf := continuous_proj σ J
      isOpen_K := isOpen_stabLoc σ J L
      isCompact_K := isCompact_stabLoc σ J L
      ext := fun _ _ ha hf => GAd_ext σ J ha hf
      eventually_mem := eventually_proj_mem_stabLoc σ J L
      exists_eq := fun a y hy => ?_
      isOpen_level := ?_
      isCompact_level := fun C hC => ?_ }
  · obtain ⟨g, hg, -⟩ := existsUnique_projFinLoc_eq σ J L y hy
    refine ⟨ofInf σ J (embArchPi σ J a) * ofFin σ J g, fun w => ?_, fun v => ?_⟩
    · simp
    · simp [hg]
  · have e : {x : GAd σ J | ∀ v, proj σ J v x ∈ stabLoc σ J L v} = (levelOpen σ J L : Set (GAd σ J)) := by
      ext x
      simp [mem_levelOpen]
    rw [e]
    exact isOpen_levelOpen σ J L
  · exact isCompact_of_ext ((isRestrGroup_GAd σ J L).isCompact_cyl ∅ C (fun _ => ∅) hC (by simp))
      fun x => by simp [GlobalTheory.AdelicU.cyl]
section Exist
variable (S : Finset (HeightOneSpectrum (𝓞 F))) (μa : ∀ w, Measure (GArch σ J w)) (μf : ∀ v, Measure (GLoc σ J v))
  (νf : ∀ v : {v // v ∉ S}, Measure (GLoc σ J v)) [∀ w, (μa w).IsHaarMeasure] [∀ v, (μf v).IsHaarMeasure]
  [∀ v, (νf v).IsHaarMeasure]
theorem existsUnique_isRestrictedProd (h : ∀ᶠ v in cofinite, μf v (stabLoc σ J L v) = 1) :
    ∃! μ, IsRestrictedProd σ J L μa μf μ := (restrGroup_GAd σ J L).existsUnique_isHaarProd μa μf h
theorem existsUnique_isRestrictedProdFin (h : ∀ᶠ v in cofinite, μf v (stabLoc σ J L v) = 1) :
    ∃! μ, IsRestrictedProdFin σ J L μf μ := (restrGroup_GFin σ J L).existsUnique_isHaarProd (fun w => w.elim) μf (ha := fun w => w.elim) h
end Exist
theorem exists_isRestrictedProd : ∃ μ, IsRestrictedProd σ J L (fun _ => haar) (haarLoc σ J L) μ := (existsUnique_isRestrictedProd σ J L (fun _ => haar) (haarLoc σ J L)
    (Filter.Eventually.of_forall fun v => haarLoc_stabLoc σ J L v)).exists
section Api
variable {σ J L} {S : Finset (HeightOneSpectrum (𝓞 F))} {μa : ∀ w, Measure (GArch σ J w)}
  {μf : ∀ v, Measure (GLoc σ J v)} {νf : ∀ v : {v // v ∉ S}, Measure (GLoc σ J v)} {μ μ' : Measure (GAd σ J)}
theorem IsRestrictedProd.unique (h : IsRestrictedProd σ J L μa μf μ) (h' : IsRestrictedProd σ J L μa μf μ') :
    μ = μ' := IsHaarProd.unique (isOpen_stabLoc σ J L) (isCompact_stabLoc σ J L) h h'
section Indep
variable (L' : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L']
end Indep
theorem IsRestrictedProd.measure_level (h : IsRestrictedProd σ J L μa μf μ) {A : ∀ w, Set (GArch σ J w)}
    (hA : ∀ w, MeasurableSet (A w)) :
    μ {g | (∀ w, projArch σ J w g ∈ A w) ∧ g ∈ levelOpen σ J L} =
      (∏ w, μa w (A w)) * ∏ᶠ v, μf v (stabLoc σ J L v) := by
  have e : {g | (∀ w, projArch σ J w g ∈ A w) ∧ g ∈ levelOpen σ J L} =
      {g | (∀ w, projArch σ J w g ∈ A w) ∧ ∀ v, proj σ J v g ∈ stabLoc σ J L v} :=
    Set.ext fun g => and_congr Iff.rfl mem_levelOpen
  rw [e]
  exact h.isCylProd.measure_level (fun v => (isOpen_stabLoc σ J L v).measurableSet) hA
theorem IsRestrictedProdFin.measure_level {ν : Measure (GFin σ J)} (h : IsRestrictedProdFin σ J L μf ν) :
    ν (levelOffFin σ J L ∅) = ∏ᶠ v, μf v (stabLoc σ J L v) := by
  unfold IsRestrictedProdFin IsHaarProdFin IsHaarProd at h
  have hm := h.2.2.2.measure_level (fun v => (isOpen_stabLoc σ J L v).measurableSet) (A := fun w => w.elim)
    (fun w => w.elim)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hm
  rw [← hm]
  congr 1
  ext g
  simp [mem_levelOffFin]
theorem IsRestrictedProdFinAway.measure_level {ν : Measure (finAwayPts σ J S)}
    (h : IsRestrictedProdFinAway σ J L S νf ν) :
    ν {g | g.1 ∈ levelOff σ J L S} = ∏ᶠ v : {v // v ∉ S}, νf v (stabLoc σ J L v) := by
  unfold IsRestrictedProdFinAway IsHaarProdFin IsHaarProd at h
  have hm := h.2.2.2.measure_level (fun v => (isOpen_stabLoc σ J L v.1).measurableSet) (A := fun w => w.elim)
    (fun w => w.elim)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hm
  rw [← hm]
  congr 1
  ext g
  have hg := mem_finAwayPts.1 g.2
  simp only [Set.mem_setOf_eq, mem_levelOff]
  constructor
  · rintro ⟨-, -, h3⟩
    exact ⟨fun w => w.elim, fun v => h3 v v.2⟩
  · rintro ⟨-, h3⟩
    exact ⟨hg.1, hg.2, fun v hv => h3 ⟨v, hv⟩⟩
theorem atAwayContEquiv_symm_apply (p : (∀ v : S, GLoc σ J v) × awayPts σ J S) :
    (atAwayContEquiv σ J S).symm p = embAt σ J S p.1 * p.2 :=
  atAwayEquiv_symm_apply σ J S p
theorem IsRestrictedProdAway.prod [∀ v, (μf v).IsHaarMeasure] {ν : Measure (awayPts σ J S)}
    (h : IsRestrictedProdAway σ J L S μa (fun v => μf v) ν) :
    IsRestrictedProd σ J L μa μf
      (((Measure.pi fun v : S => μf v).prod ν).map (atAwayContEquiv σ J S).symm) := by
  unfold IsRestrictedProdAway at h
  unfold IsRestrictedProd
  have hat : ∀ p : (∀ v : S, GLoc σ J v) × awayPts σ J S, ∀ w, projArch σ J w (embAt σ J S p.1) = 1 :=
    fun p w => mem_finPts_iff_forall.1 (mem_atPts.1 (embAt_mem σ J S p.1)).1 w
  refine IsHaarProd.prod_away (K := stabLoc σ J L) (μf := μf) h (isOpen_stabLoc σ J L) (atAwayContEquiv σ J S).symm
    (fun w p => ?_) (fun v p => ?_) (fun v p => ?_)
  · rw [atAwayContEquiv_symm_apply, map_mul, hat p w, one_mul]
    rfl
  · rw [atAwayContEquiv_symm_apply, map_mul, proj_embAt, mem_awayPts.1 p.2.2 v v.2, mul_one]
  · rw [atAwayContEquiv_symm_apply, map_mul, (mem_atPts.1 (embAt_mem σ J S p.1)).2 v v.2, one_mul]
    rfl
omit [Submodule.IsLattice E L] in

theorem IsRestrictedProdFin.prod [∀ w, (μa w).IsHaarMeasure] {ν : Measure (GFin σ J)}
    (h : IsRestrictedProdFin σ J L μf ν) :
    IsRestrictedProd σ J L μa μf (((Measure.pi μa).prod ν).map (archFinEquiv σ J).symm) := by
  unfold IsRestrictedProdFin at h
  unfold IsRestrictedProd
  refine IsHaarProdFin.prod_arch h (archFinEquiv σ J).symm (fun w p => ?_) (fun v p => ?_)
  · rw [archFinEquiv_symm_apply]
    simp
  · rw [archFinEquiv_symm_apply]
    simp
end Api
example : ∃ ν, IsRestrictedProdFin σ J L (haarLoc σ J L) ν ∧ ν (levelOffFin σ J L ∅) = 1 := by
  obtain ⟨ν, hν⟩ := (existsUnique_isRestrictedProdFin σ J L _ (Eventually.of_forall (haarLoc_stabLoc σ J L))).exists
  exact ⟨ν, hν, by simp [hν.measure_level]⟩
example {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)} {μ : Measure (GAd σ J)}
    (h : IsRestrictedProd σ J L μa μf μ) : ¬ IsRestrictedProd σ J L μa μf ((2 : ℝ≥0) • μ) := fun h' => by
  have := h.haar
  let C : TopologicalSpace.PositiveCompacts (GAd σ J) := Classical.arbitrary _
  have e := congrArg (fun m : Measure (GAd σ J) => m C) (h'.unique h)
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e
  have := (ENNReal.mul_left_inj (measure_pos_of_nonempty_interior μ C.interior_nonempty).ne'
    C.isCompact.measure_lt_top.ne).1 (e.trans (one_mul _).symm)
  norm_num at this
example : ∃ μa μf μ, IsRestrictedProd σ J (stdLattice E n) μa μf μ :=
  haveI := isLattice_stdLattice (E := E) (n := n)
  ⟨_, _, (exists_isRestrictedProd σ J _).choose, (exists_isRestrictedProd σ J _).choose_spec⟩
end GlobalTheory.AdelicU
end


