-- Prove2me | Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPetersson
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPetersson
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T04:40:27.983983+00:00
-- url     : https://prove2.me/theorems/3cee2dd0-7360-5cd9-af16-cab96fdec007
-- title:
--   Class Sum Eq Const Mul Petersson
-- statement:
--   Definitions and structural lemmas for Class Sum Eq Const Mul Petersson, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassSumEqConstMulPetersson.lean

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexConj
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxCompactUnitaryConjRelIndexEqStatement
import Definitions.hex_18.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_8d.hex_8e.Thm_GlobalTheory_ClassPet_classSum_add_left
import Theorems.hex_0b.hex_bd.Thm_GlobalTheory_ClassPet_classSum_add_right
import Theorems.hex_0d.hex_b4.Thm_GlobalTheory_ClassPet_classSum_smul_left
import Theorems.hex_1a.hex_e2.Thm_GlobalTheory_ClassPet_classSum_smul_right
import Theorems.hex_6f.hex_58.Thm_GlobalTheory_ClassPet_congSub_le_umax
import Theorems.hex_12.hex_cd.Thm_GlobalTheory_ClassPet_congSub_mul_le
import Theorems.hex_9a.hex_ce.Thm_GlobalTheory_ClassPet_exists_cosetReps
import Theorems.hex_ff.hex_47.Thm_GlobalTheory_ClassPet_relIndex_ne_zero_of_cover
import Theorems.hex_f5.hex_b6.Thm_GlobalTheory_ClassRefine_classSum_smaller_level
import Theorems.hex_29.hex_96.Thm_GlobalTheory_CoefDuty_Model_exists_isClassReps
import Theorems.hex_5e.hex_b7.Thm_GlobalTheory_CoefDuty_Model_isBounded_umax
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_CongIndex_finite_index_conj
import Theorems.hex_30.hex_04.Thm_GlobalTheory_DefiniteClassFinite_exists_finset_double_cosets_Umax
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
theorem umax_bounded : IsBounded (Umax L n) := GlobalTheory.CoefDuty.Model.isBounded_umax
theorem congSub_bounded (N : ℕ) : IsBounded (congSub L n N) :=
  ⟨{1}, fun κ hκ => ⟨1, by simp, by simpa using hκ.1⟩⟩
theorem congSub_relIndex_le {N : ℕ} (hN : 0 < N) {J : Subgroup (GAf L n)} (hJ : IsBounded J)
    (hle : congSub L n N ≤ J) : (congSub L n N).relIndex J ≠ 0 := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := GlobalTheory.CongIndex.finite_index_conj L n J hJ 1 N hN
  exact relIndex_ne_zero_of_cover F (fun κ hκ => hF κ hκ) hle
theorem congSub_relIndex_ne_zero {N : ℕ} (hN : 0 < N) : (congSub L n N).relIndex (Umax L n) ≠ 0 :=
  congSub_relIndex_le hN umax_bounded (congSub_le_umax N)
theorem exists_reps_cong {N : ℕ} (hN : 0 < N) : ∃ T, IsClassReps (congSub L n N) T := by
  classical
  obtain ⟨T, hT⟩ := GlobalTheory.DefiniteClassFinite.exists_finset_double_cosets_Umax L n
  obtain ⟨-, ⟨F, hF⟩, -⟩ := GlobalTheory.CongIndex.finite_index_conj L n (Umax L n) umax_bounded 1 N hN
  refine GlobalTheory.CoefDuty.Model.exists_isClassReps _ (Finset.image₂ (· * ·) T F) (fun g => ?_)
  obtain ⟨γ, t, u, ht, hu, rfl⟩ := hT g
  obtain ⟨f, hf, hfu⟩ := hF u hu
  exact ⟨t * f, Finset.mem_image₂_of_mem ht hf, γ, f⁻¹ * u, hfu, by group⟩
variable (L n) in
open Classical in

def reps (N : ℕ) : Finset (GAf L n) :=
  if h : ∃ T, IsClassReps (congSub L n N) T then h.choose else ∅
theorem reps_spec {N : ℕ} (hN : 0 < N) : IsClassReps (congSub L n N) (reps L n N) := by
  rw [reps, dif_pos (exists_reps_cong hN)]
  exact (exists_reps_cong hN).choose_spec
def InvAt {W : Type} (N : ℕ) (f : GAf L n → W) : Prop := ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g
theorem InvAt.mul_right {W : Type} {N : ℕ} {f : GAf L n → W} (h : InvAt N f) (k : ℕ) : InvAt (N * k) f :=
  fun κ hκ g => h κ (NG.Cong.of_mul_left L n hκ) g
theorem InvAt.mul_left {W : Type} {N : ℕ} {f : GAf L n → W} (h : InvAt N f) (k : ℕ) : InvAt (k * N) f :=
  fun κ hκ g => h κ (NG.Cong.of_mul_right L n hκ) g
theorem InvAt.add {W : Type} [AddCommGroup W] {N : ℕ} {f f' : GAf L n → W} (h : InvAt N f) (h' : InvAt N f') :
    InvAt N (f + f') := fun κ hκ g => by simp only [Pi.add_apply, h κ hκ g, h' κ hκ g]
theorem InvAt.smul {W : Type} [AddCommGroup W] [Module ℂ W] {N : ℕ} {f : GAf L n → W} (h : InvAt N f) (c : ℂ) :
    InvAt N (c • f) := fun κ hκ g => by simp only [Pi.smul_apply, h κ hκ g]
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
def petN (N : ℕ) (f f' : GAf L n → a.W) : ℂ :=
  ((congSub L n N).relIndex (Umax L n) : ℂ)⁻¹ * classSum a β (congSub L n N) (reps L n N) f f'
theorem refine_eq (hβ : IsInvForm a β) {J J' : Subgroup (GAf L n)} {T T' : Finset (GAf L n)} (hJ : IsBounded J)
    (hle : J' ≤ J) (hne : J'.relIndex J ≠ 0) (hT : IsClassReps J T) (hT' : IsClassReps J' T')
    {f f' : GAf L n → a.W} (hf : f ∈ NG.AFall L n a.ρ) (hf' : f' ∈ NG.AFall L n a.ρ)
    (hinv : ∀ κ ∈ J, ∀ g, β (f (g * κ)) (f' (g * κ)) = β (f g) (f' g)) :
    classSum a β J' T' f f' = (J'.relIndex J : ℂ) * classSum a β J T f f' := by
  obtain ⟨F, hFJ, hFu, hFc⟩ := exists_cosetReps hle hne
  rw [GlobalTheory.ClassRefine.classSum_smaller_level L n a β hβ J J' T T' hJ hle hne hT hT' f hf f' hf' (fun κ hκ g => hinv κ (hle hκ) g) F hFJ hFu]
  rw [classSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (fun u hu => hinv u (hFJ u hu) t), Finset.sum_const, hFc, nsmul_eq_mul]
  ring
theorem petN_dvd (hβ : IsInvForm a β) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    {f f' : GAf L n → a.W} (hf : f ∈ NG.AFall L n a.ρ) (hf' : f' ∈ NG.AFall L n a.ρ)
    (hfN : InvAt N f) (hfN' : InvAt N f') : petN a β M f f' = petN a β N f f' := by
  obtain ⟨k, rfl⟩ := hNM
  have hle : congSub L n (N * k) ≤ congSub L n N := congSub_mul_le N k
  have hne : (congSub L n (N * k)).relIndex (congSub L n N) ≠ 0 :=
    congSub_relIndex_le hM (congSub_bounded N) hle
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hle (congSub_le_umax N)
  have hU : (congSub L n N).relIndex (Umax L n) ≠ 0 := congSub_relIndex_ne_zero hN
  unfold petN
  rw [refine_eq a β hβ (congSub_bounded N) hle hne (reps_spec hN) (reps_spec hM) hf hf'
    (fun κ hκ g => by rw [hfN κ hκ g, hfN' κ hκ g]), ← hmul, Nat.cast_mul]
  have h1 : ((congSub L n (N * k)).relIndex (congSub L n N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hne
  have h2 : ((congSub L n N).relIndex (Umax L n) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hU
  field_simp
end GlobalTheory.ClassPet
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open Classical in

def lev {W : Type} (f : GAf L n → W) : ℕ := if h : ∃ N, 0 < N ∧ InvAt N f then h.choose else 1
theorem lev_spec {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GQ L n) W} {f : GAf L n → W}
    (hf : f ∈ NG.AFall L n ρ) : 0 < lev f ∧ InvAt (lev f) f := by
  have h : ∃ N, 0 < N ∧ InvAt N f := hf.2
  rw [lev, dif_pos h]
  exact h.choose_spec
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
def normalizedClassPairing (f f' : GAf L n → a.W) : ℂ := petN a β (lev f * lev f') f f'
theorem petersson_level_eq_of_invariant_forms (hβ : IsInvForm a β) {f f' : GAf L n → a.W} (hf : f ∈ NG.AFall L n a.ρ)
    (hf' : f' ∈ NG.AFall L n a.ρ) {N : ℕ} (hN : 0 < N) (hfN : InvAt N f) (hfN' : InvAt N f') :
    normalizedClassPairing a β f f' = petN a β N f f' := by
  obtain ⟨h1, h1'⟩ := lev_spec hf
  obtain ⟨h2, h2'⟩ := lev_spec hf'
  have hM : 0 < lev f * lev f' := Nat.mul_pos h1 h2
  unfold normalizedClassPairing
  rw [← petN_dvd a β hβ hM (Nat.mul_pos hM hN) (Dvd.intro N rfl) hf hf' (h1'.mul_right _) (h2'.mul_left _),
    petN_dvd a β hβ hN (Nat.mul_pos hM hN) (Dvd.intro_left _ rfl) hf hf' hfN hfN']
theorem petN_add_left (N : ℕ) (f₁ f₂ f' : GAf L n → a.W) :
    petN a β N (f₁ + f₂) f' = petN a β N f₁ f' + petN a β N f₂ f' := by
  simp only [petN, classSum_add_left, mul_add]
theorem petN_smul_left (N : ℕ) (c : ℂ) (f f' : GAf L n → a.W) :
    petN a β N (c • f) f' = starRingEnd ℂ c * petN a β N f f' := by
  simp only [petN, classSum_smul_left]; ring
theorem petN_add_right (N : ℕ) (f f₁ f₂ : GAf L n → a.W) :
    petN a β N f (f₁ + f₂) = petN a β N f f₁ + petN a β N f f₂ := by
  simp only [petN, classSum_add_right, mul_add]
theorem petN_smul_right (N : ℕ) (c : ℂ) (f f' : GAf L n → a.W) :
    petN a β N f (c • f') = c * petN a β N f f' := by
  simp only [petN, classSum_smul_right]; ring
variable (L n) in

def projAF {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GQ L n) W) :
    (GAf L n → W) →ₗ[ℂ] (GAf L n → W) :=
  (NG.AFall L n ρ).subtype ∘ₗ
    (NG.AFall L n ρ).projectionOnto (Submodule.exists_isCompl (NG.AFall L n ρ)).choose
      (Submodule.exists_isCompl (NG.AFall L n ρ)).choose_spec
theorem projAF_mem {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GQ L n) W) (x : GAf L n → W) :
    projAF L n ρ x ∈ NG.AFall L n ρ := Submodule.coe_mem _
def petFun (x y : GAf L n → a.W) : ℂ := normalizedClassPairing a β (projAF L n a.ρ x) (projAF L n a.ρ y)
theorem petFun_add_left (hβ : IsInvForm a β) (x₁ x₂ y : GAf L n → a.W) :
    petFun a β (x₁ + x₂) y = petFun a β x₁ y + petFun a β x₂ y := by
  obtain ⟨p1, i1⟩ := lev_spec (projAF_mem a.ρ x₁)
  obtain ⟨p2, i2⟩ := lev_spec (projAF_mem a.ρ x₂)
  obtain ⟨p3, i3⟩ := lev_spec (projAF_mem a.ρ y)
  have hN : 0 < lev (projAF L n a.ρ x₁) * lev (projAF L n a.ρ x₂) * lev (projAF L n a.ρ y) :=
    Nat.mul_pos (Nat.mul_pos p1 p2) p3
  have j1 := (i1.mul_right (lev (projAF L n a.ρ x₂))).mul_right (lev (projAF L n a.ρ y))
  have j2 := (i2.mul_left (lev (projAF L n a.ρ x₁))).mul_right (lev (projAF L n a.ρ y))
  have j3 := i3.mul_left (lev (projAF L n a.ρ x₁) * lev (projAF L n a.ρ x₂))
  unfold petFun
  rw [map_add, petersson_level_eq_of_invariant_forms a β hβ (Submodule.add_mem _ (projAF_mem _ _) (projAF_mem _ _)) (projAF_mem _ _) hN (j1.add j2) j3,
    petersson_level_eq_of_invariant_forms a β hβ (projAF_mem _ _) (projAF_mem _ _) hN j1 j3, petersson_level_eq_of_invariant_forms a β hβ (projAF_mem _ _) (projAF_mem _ _) hN j2 j3,
    petN_add_left]
theorem petFun_add_right (hβ : IsInvForm a β) (x y₁ y₂ : GAf L n → a.W) :
    petFun a β x (y₁ + y₂) = petFun a β x y₁ + petFun a β x y₂ := by
  obtain ⟨p1, i1⟩ := lev_spec (projAF_mem a.ρ x)
  obtain ⟨p2, i2⟩ := lev_spec (projAF_mem a.ρ y₁)
  obtain ⟨p3, i3⟩ := lev_spec (projAF_mem a.ρ y₂)
  have hN : 0 < lev (projAF L n a.ρ x) * lev (projAF L n a.ρ y₁) * lev (projAF L n a.ρ y₂) :=
    Nat.mul_pos (Nat.mul_pos p1 p2) p3
  have j1 := (i1.mul_right (lev (projAF L n a.ρ y₁))).mul_right (lev (projAF L n a.ρ y₂))
  have j2 := (i2.mul_left (lev (projAF L n a.ρ x))).mul_right (lev (projAF L n a.ρ y₂))
  have j3 := i3.mul_left (lev (projAF L n a.ρ x) * lev (projAF L n a.ρ y₁))
  unfold petFun
  rw [map_add, petersson_level_eq_of_invariant_forms a β hβ (projAF_mem _ _) (Submodule.add_mem _ (projAF_mem _ _) (projAF_mem _ _)) hN j1 (j2.add j3),
    petersson_level_eq_of_invariant_forms a β hβ (projAF_mem _ _) (projAF_mem _ _) hN j1 j2, petersson_level_eq_of_invariant_forms a β hβ (projAF_mem _ _) (projAF_mem _ _) hN j1 j3,
    petN_add_right]
theorem petFun_smul_left (hβ : IsInvForm a β) (c : ℂ) (x y : GAf L n → a.W) :
    petFun a β (c • x) y = starRingEnd ℂ c * petFun a β x y := by
  obtain ⟨p1, i1⟩ := lev_spec (projAF_mem a.ρ x)
  obtain ⟨p3, i3⟩ := lev_spec (projAF_mem a.ρ y)
  have hN : 0 < lev (projAF L n a.ρ x) * lev (projAF L n a.ρ y) := Nat.mul_pos p1 p3
  have j1 := i1.mul_right (lev (projAF L n a.ρ y))
  have j3 := i3.mul_left (lev (projAF L n a.ρ x))
  unfold petFun
  rw [map_smul, petersson_level_eq_of_invariant_forms a β hβ (Submodule.smul_mem _ c (projAF_mem _ _)) (projAF_mem _ _) hN (j1.smul c) j3,
    petersson_level_eq_of_invariant_forms a β hβ (projAF_mem _ _) (projAF_mem _ _) hN j1 j3, petN_smul_left]
theorem petFun_smul_right (hβ : IsInvForm a β) (c : ℂ) (x y : GAf L n → a.W) :
    petFun a β x (c • y) = c * petFun a β x y := by
  obtain ⟨p1, i1⟩ := lev_spec (projAF_mem a.ρ x)
  obtain ⟨p3, i3⟩ := lev_spec (projAF_mem a.ρ y)
  have hN : 0 < lev (projAF L n a.ρ x) * lev (projAF L n a.ρ y) := Nat.mul_pos p1 p3
  have j1 := i1.mul_right (lev (projAF L n a.ρ y))
  have j3 := i3.mul_left (lev (projAF L n a.ρ x))
  unfold petFun
  rw [map_smul, petersson_level_eq_of_invariant_forms a β hβ (projAF_mem _ _) (Submodule.smul_mem _ c (projAF_mem _ _)) hN j1 (j3.smul c),
    petersson_level_eq_of_invariant_forms a β hβ (projAF_mem _ _) (projAF_mem _ _) hN j1 j3, petN_smul_right]
def petForm (hβ : IsInvForm a β) : (GAf L n → a.W) →ₗ⋆[ℂ] (GAf L n → a.W) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (petFun a β) (petFun_add_left a β hβ)
    (petFun_smul_left a β hβ) (petFun_add_right a β hβ) (petFun_smul_right a β hβ)
end GlobalTheory.ClassPet
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
end GlobalTheory.ClassPet
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
end GlobalTheory.ClassPet


