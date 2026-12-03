-- Prove2me | Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:09:36.803703+00:00
-- url     : https://prove2.me/theorems/00810121-7c55-50d0-a251-b30103784b97
-- title:
--   GLint Eq KOAnd Princ Eq KOne
-- statement:
--   Definitions and structural lemmas for GLint Eq KOAnd Princ Eq KOne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/GLintEqKOAndPrincEqKOne.lean

import Mathlib
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_78.Thm_GlobalTheory_AdelicU_cm_conj_conj
import Theorems.hex_6e.hex_87.Thm_GlobalTheory_AdelicU_comp_conj_conj
import Theorems.hex_ee.hex_f3.Thm_GlobalTheory_AdelicU_continuous_splitAlgEquiv_symm
import Theorems.hex_2d.hex_d9.Thm_GlobalTheory_AdelicU_continuous_splitProj
import Theorems.hex_6b.hex_ab.Thm_GlobalTheory_AdelicU_existsUnique_splitPrime_eq
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_4f.hex_a9.Thm_GlobalTheory_AdelicU_isCMExt_of_isCMField
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_AdelicU_isEmbedding_matHom
import Theorems.hex_67.hex_77.Thm_GlobalTheory_AdelicU_isSelfDualAt_stdLattice_one
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective
import Theorems.hex_2e.hex_6c.Thm_GlobalTheory_AdelicU_mem_intLoc_iff_split
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_mem_stabLoc
import Theorems.hex_6e.hex_b8.Thm_GlobalTheory_AdelicU_splitIdem_comp
import Theorems.hex_e6.hex_ab.Thm_GlobalTheory_AdelicU_splitIdem_mem
import Theorems.hex_07.hex_c3.Thm_GlobalTheory_AdelicU_splitIdem_mul
import Theorems.hex_b6.hex_fd.Thm_GlobalTheory_AdelicU_splitProj_comp
import Theorems.hex_43.hex_b8.Thm_GlobalTheory_AdelicU_splitProj_inclR
import Theorems.hex_d5.hex_0b.Thm_GlobalTheory_AdelicU_split_ext
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e5.hex_f4.Thm_GlobalTheory_Idele_mem_smul_iff
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (bc stabGL GLint princ cT)
section Pure
variable {K : Type} [Field K] {m : Type} [Fintype m] [DecidableEq m]
def dualConj (A : GL m K) : GL m K →* GL m K where
  toFun x :=
    { val := (A * x⁻¹ * A⁻¹).1ᵀ
      inv := (A * x * A⁻¹).1ᵀ
      val_inv := by rw [← Matrix.transpose_mul, ← Units.val_mul]; group; simp
      inv_val := by rw [← Matrix.transpose_mul, ← Units.val_mul]; group; simp }
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by
    change (A * (x * y)⁻¹ * A⁻¹).1ᵀ = (A * x⁻¹ * A⁻¹).1ᵀ * (A * y⁻¹ * A⁻¹).1ᵀ
    rw [← Matrix.transpose_mul, ← Units.val_mul]
    exact congrArg (fun z : GL m K => z.1ᵀ) (by group))
theorem dualConj_val (A x : GL m K) : (dualConj A x).1 = (A.1 * (x⁻¹).1 * (A⁻¹).1)ᵀ := rfl
theorem eq_dualConj_iff {A x y : GL m K} : y = dualConj A x ↔ y.1ᵀ * A.1 * x.1 = A.1 := by
  rw [Units.ext_iff, dualConj_val, ← Matrix.transpose_inj, Matrix.transpose_transpose, Units.eq_mul_inv_iff_mul_eq,
    Units.eq_mul_inv_iff_mul_eq]
theorem continuous_dualConj_val [TopologicalSpace K] [IsTopologicalRing K] (A : GL m K) :
    Continuous fun x : GL m K => (dualConj A x).1 :=
  ((continuous_const.matrix_mul Units.continuous_coe_inv).matrix_mul continuous_const).matrix_transpose
theorem mem_GLint_iff {O : Subring K} {x : GL m K} :
    x ∈ GLint m O ↔ (∀ i j, x.1 i j ∈ O) ∧ ∀ i j, (x⁻¹).1 i j ∈ O := by
  refine ⟨?_, fun h => ⟨⟨Matrix.of fun i j => ⟨_, h.1 i j⟩, Matrix.of fun i j => ⟨_, h.2 i j⟩, ?_, ?_⟩, rfl⟩⟩
  · rintro ⟨y, rfl⟩
    exact ⟨fun i j => (y.1 i j).2, fun i j => ((y⁻¹).1 i j).2⟩
  · refine Matrix.map_injective O.subtype_injective ?_
    simp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact x.mul_inv
  · refine Matrix.map_injective O.subtype_injective ?_
    simp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact x.inv_mul
theorem bc_injective {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B} (hφ : Function.Injective φ) :
    Function.Injective (bc (n := m) φ) := fun _ _ e =>
  Units.ext (Matrix.map_injective hφ (congrArg Units.val e))
theorem bc_residue_surjective (O : Type) [CommRing O] [IsLocalRing O] :
    Function.Surjective (bc (n := m) (IsLocalRing.residue O)) := fun g => by
  choose M hM using fun a b => IsLocalRing.residue_surjective (R := O) (g.1 a b)
  have hM' : (Matrix.of M).map (IsLocalRing.residue O) = g.1 := Matrix.ext hM
  have hdet : IsUnit (Matrix.of M).det := (isUnit_map_iff (IsLocalRing.residue O) _).1 (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM']
    exact (Matrix.GeneralLinearGroup.det g).isUnit)
  exact ⟨Matrix.GeneralLinearGroup.mk'' _ hdet, Units.ext hM'⟩
end Pure
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
section Vec
omit [NumberField E] in

def splitVec (τ : E →ₐ[F] Fv F v) (y : Fin n → Fv F v ⊗[F] E) : Fin n → Fv F v := fun i => splitProj τ (y i)
def splitIncl (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (u : Fin n → Fv F v) : Fin n → Fv F v ⊗[F] E :=
  fun i => u i • splitIdem h τ
omit [NumberField E] in
theorem splitVec_add (τ : E →ₐ[F] Fv F v) (y z : Fin n → Fv F v ⊗[F] E) :
    splitVec τ (y + z) = splitVec τ y + splitVec τ z := funext fun _ => map_add _ _ _
omit [NumberField E] in
theorem splitVec_smul (τ : E →ₐ[F] Fv F v) (c : Fv F v ⊗[F] E) (y : Fin n → Fv F v ⊗[F] E) :
    splitVec τ (c • y) = splitProj τ c • splitVec τ y := funext fun _ => map_mul _ _ _
omit [NumberField E] in
theorem splitVec_mulVec (τ : E →ₐ[F] Fv F v) (M : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))
    (y : Fin n → Fv F v ⊗[F] E) : splitVec τ (M *ᵥ y) = M.map (splitProj τ) *ᵥ splitVec τ y :=
  funext fun i => RingHom.map_mulVec (splitProj τ : Fv F v ⊗[F] E →+* Fv F v) M y i
@[simp] theorem splitVec_splitIncl (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (u : Fin n → Fv F v) :
    splitVec τ (splitIncl h τ u) = u := funext fun i => by simp [splitVec, splitIncl]
@[simp] theorem splitVec_comp_splitIncl (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (u : Fin n → Fv F v) :
    splitVec (τ.comp σ) (splitIncl h τ u) = 0 := funext fun i => by simp [splitVec, splitIncl]
@[simp] theorem splitVec_splitIncl_comp (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (u : Fin n → Fv F v) :
    splitVec τ (splitIncl h (τ.comp σ) u) = 0 := funext fun i => by simp [splitVec, splitIncl, splitIdem_comp]
theorem splitIncl_splitVec (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (y : Fin n → Fv F v ⊗[F] E) :
    splitIncl h τ (splitVec τ y) = splitIdem h τ • y := funext fun i => (splitIdem_mul h τ (y i)).symm
theorem splitVec_ext (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) {y z : Fin n → Fv F v ⊗[F] E}
    (h1 : splitVec τ y = splitVec τ z) (h2 : splitVec (τ.comp σ) y = splitVec (τ.comp σ) z) : y = z :=
  funext fun i => split_ext h τ (congrFun h1 i) (congrFun h2 i)
def splitVecEquiv (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) :
    (Fin n → Fv F v ⊗[F] E) ≃ₗ[Fv F v] (Fin n → Fv F v) × (Fin n → Fv F v) where
  toFun y := (splitVec τ y, splitVec (τ.comp σ) y)
  invFun p := splitIncl h τ p.1 + splitIncl h (τ.comp σ) p.2
  map_add' y z := by simp [splitVec_add]
  map_smul' c y := Prod.ext (funext fun i => map_smul (splitProj τ) c (y i))
    (funext fun i => map_smul (splitProj (τ.comp σ)) c (y i))
  left_inv y := splitVec_ext h τ (by simp [splitVec_add]) (by simp [splitVec_add])
  right_inv p := by simp [splitVec_add]
omit [NumberField E] in

def splitGram (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v) : GL (Fin n) (Fv F v) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (J.map τ) (by
    rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]; exact (map_ne_zero τ).2 hJ.2)
omit [NumberField E] in
@[simp] theorem splitGram_val (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v) : (splitGram hJ τ).1 = J.map τ := rfl
omit [NumberField E] in

theorem map_comp_conj (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v) : J.map (τ.comp σ) = (J.map τ)ᵀ :=
  Matrix.ext fun i j => congrArg τ (hJ.1 j i)
omit [NumberField E] in
theorem JR_map_splitProj (J : Matrix (Fin n) (Fin n) E) (τ : E →ₐ[F] Fv F v) :
    (JR (Fv F v) J).map (splitProj τ) = J.map τ := Matrix.ext fun i j => splitProj_inclR τ (J i j)
omit [NumberField E] in

theorem splitProj_hLin (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (τ : E →ₐ[F] Fv F v)
    (y x : Fin n → Fv F v ⊗[F] E) :
    splitProj τ (hLin σ J (Fv F v) y x) = splitVec (τ.comp σ) x ⬝ᵥ J.map τ *ᵥ splitVec τ y := by
  simp only [hLin, hR, Formalism.UG.hform, map_sum, map_mul, ← splitProj_comp, JR, Matrix.map_apply, splitProj_inclR,
    dotProduct, Matrix.mulVec, splitVec, Finset.mul_sum, mul_assoc]
theorem splitProj_comp_hLin (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v)
    (y x : Fin n → Fv F v ⊗[F] E) :
    splitProj (τ.comp σ) (hLin σ J (Fv F v) y x) = splitVec (τ.comp σ) y ⬝ᵥ J.map τ *ᵥ splitVec τ x := by
  rw [splitProj_hLin, comp_conj_conj h, map_comp_conj hJ, Matrix.mulVec_transpose, dotProduct_comm,
    ← Matrix.dotProduct_mulVec]
end Vec
section Group
omit [NumberField E] in
variable (σ J) in

def splitHom (τ : E →ₐ[F] Fv F v) : GLoc σ J v →* GL (Fin n) (Fv F v) :=
  (bc (splitProj τ : Fv F v ⊗[F] E →+* Fv F v)).comp (matHom _ σ J)
omit [NumberField E] in
theorem splitHom_val (τ : E →ₐ[F] Fv F v) (g : GLoc σ J v) :
    (splitHom σ J τ g).1 = (matHom _ σ J g).1.map (splitProj τ) := rfl
omit [NumberField E] in
theorem splitVec_matHom_mulVec (τ : E →ₐ[F] Fv F v) (g : GLoc σ J v) (y : Fin n → Fv F v ⊗[F] E) :
    splitVec τ ((matHom _ σ J g).1 *ᵥ y) = (splitHom σ J τ g).1 *ᵥ splitVec τ y := splitVec_mulVec τ _ y
omit [NumberField E] in
theorem map_unitary (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (τ : E →ₐ[F] Fv F v)
    (M : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) :
    (cT (sigR _ σ) M * JR (Fv F v) J * M).map (splitProj τ) =
      (M.map (splitProj (τ.comp σ)))ᵀ * J.map τ * M.map (splitProj τ) := by
  rw [Matrix.map_mul, Matrix.map_mul, JR_map_splitProj]
  congr 2
  exact Matrix.ext fun i j => (splitProj_comp τ σ _).symm
omit [NumberField E] in

theorem splitHom_unitary (τ : E →ₐ[F] Fv F v) (g : GLoc σ J v) :
    (splitHom σ J (τ.comp σ) g).1ᵀ * J.map τ * (splitHom σ J τ g).1 = J.map τ := by
  have hg : cT (sigR _ σ) (matHom _ σ J g).1 * JR (Fv F v) J * (matHom _ σ J g).1 = JR (Fv F v) J := g.2
  rw [splitHom_val, splitHom_val, ← map_unitary, hg, JR_map_splitProj]
omit [NumberField E] in

theorem pairing_splitHom (τ : E →ₐ[F] Fv F v) (g : GLoc σ J v) (u' u : Fin n → Fv F v) :
    ((splitHom σ J (τ.comp σ) g).1 *ᵥ u') ⬝ᵥ J.map τ *ᵥ ((splitHom σ J τ g).1 *ᵥ u) = u' ⬝ᵥ J.map τ *ᵥ u := by
  conv_rhs => rw [← splitHom_unitary τ g]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u', Matrix.vecMul_transpose]
omit [NumberField E] in

theorem splitHom_comp (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v) (g : GLoc σ J v) :
    splitHom σ J (τ.comp σ) g = dualConj (splitGram hJ τ) (splitHom σ J τ g) :=
  eq_dualConj_iff.2 (splitHom_unitary τ g)
theorem splitMat_ext (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) {M N : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)}
    (h1 : M.map (splitProj τ) = N.map (splitProj τ))
    (h2 : M.map (splitProj (τ.comp σ)) = N.map (splitProj (τ.comp σ))) : M = N :=
  Matrix.ext fun i j => split_ext h τ (congrFun₂ h1 i j) (congrFun₂ h2 i j)
def splitPairMat (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (a b : Matrix (Fin n) (Fin n) (Fv F v)) :
    Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := fun i j => (splitAlgEquiv h τ).symm (a i j, b i j)
@[simp] theorem splitPairMat_map (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (a b : Matrix (Fin n) (Fin n) (Fv F v)) :
    (splitPairMat h τ a b).map (splitProj τ) = a := Matrix.ext fun _ _ => splitProj_symm h τ _
@[simp] theorem splitPairMat_map_comp (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v)
    (a b : Matrix (Fin n) (Fin n) (Fv F v)) :
    (splitPairMat h τ a b).map (splitProj (τ.comp σ)) = b := Matrix.ext fun _ _ => splitProj_comp_symm h τ _
theorem splitPairMat_mul_inv (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (x y : GL (Fin n) (Fv F v)) :
    splitPairMat h τ x.1 y.1 * splitPairMat h τ (x⁻¹).1 (y⁻¹).1 = 1 :=
  splitMat_ext h τ
    (by rw [Matrix.map_mul, splitPairMat_map, splitPairMat_map, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [Matrix.map_mul, splitPairMat_map_comp, splitPairMat_map_comp, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _)])
def splitPairGL (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (x y : GL (Fin n) (Fv F v)) : GL (Fin n) (Fv F v ⊗[F] E) :=
  ⟨splitPairMat h τ x.1 y.1, splitPairMat h τ (x⁻¹).1 (y⁻¹).1, splitPairMat_mul_inv h τ x y,
    splitPairMat_mul_inv h τ x⁻¹ y⁻¹⟩
theorem splitPairMat_unitary (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v)
    {a b : Matrix (Fin n) (Fin n) (Fv F v)} (e : bᵀ * J.map τ * a = J.map τ) :
    cT (sigR _ σ) (splitPairMat h τ a b) * JR (Fv F v) J * splitPairMat h τ a b = JR (Fv F v) J := by
  refine splitMat_ext h τ ?_ ?_
  · rw [map_unitary, splitPairMat_map, splitPairMat_map_comp, JR_map_splitProj, e]
  · rw [map_unitary, comp_conj_conj h, splitPairMat_map, splitPairMat_map_comp, JR_map_splitProj, map_comp_conj hJ,
      ← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, ← Matrix.mul_assoc, e]
def splitLift (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v) (x : GL (Fin n) (Fv F v)) : GLoc σ J v :=
  (⟨splitPairGL h τ x (dualConj (splitGram hJ τ) x),
    splitPairMat_unitary h hJ τ ((eq_dualConj_iff (A := splitGram hJ τ)).1 rfl)⟩ : HR (Fv F v) σ J)
theorem matHom_splitLift (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v) (x : GL (Fin n) (Fv F v)) :
    matHom _ σ J (splitLift h hJ τ x) = splitPairGL h τ x (dualConj (splitGram hJ τ) x) := rfl
theorem splitHom_splitLift (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v) (x : GL (Fin n) (Fv F v)) :
    splitHom σ J τ (splitLift h hJ τ x) = x := Units.ext (splitPairMat_map h τ _ _)
theorem splitHom_injective (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v) :
    Function.Injective (splitHom σ J τ) := fun g g' e =>
  matHom_injective _ σ J (Units.ext (splitMat_ext h τ (congrArg Units.val e) (by
    rw [← splitHom_val, ← splitHom_val, splitHom_comp hJ, splitHom_comp hJ, e])))
theorem continuous_splitHom (τ : E →ₐ[F] Fv F v) : Continuous (splitHom σ J τ) :=
  have h1 := (isEmbedding_matHom (Fv F v) σ J).continuous
  Units.continuous_iff.2 ⟨(Units.continuous_val.comp h1).matrix_map (continuous_splitProj τ),
    (Units.continuous_coe_inv.comp h1).matrix_map (continuous_splitProj τ)⟩
theorem continuous_splitLift (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v) :
    Continuous (splitLift h hJ τ) := by
  have h1 : Continuous fun x : GL (Fin n) (Fv F v) => splitPairMat h τ x.1 (dualConj (splitGram hJ τ) x).1 :=
    continuous_matrix fun i j => (continuous_splitAlgEquiv_symm h τ).comp
      ((Units.continuous_val.matrix_elem i j).prodMk ((continuous_dualConj_val _).matrix_elem i j))
  exact (isEmbedding_matHom (Fv F v) σ J).continuous_iff.2 (Units.continuous_iff.2
    ⟨h1, (h1.comp continuous_inv).congr fun x => by
      simp only [Function.comp, map_inv, matHom_splitLift]; rfl⟩)
def splitEquiv (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v) : GLoc σ J v ≃ₜ* GL (Fin n) (Fv F v) where
  toFun := splitHom σ J τ
  invFun := splitLift h hJ τ
  left_inv g := splitHom_injective h hJ τ (splitHom_splitLift h hJ τ _)
  right_inv := splitHom_splitLift h hJ τ
  map_mul' := map_mul _
  continuous_toFun := continuous_splitHom τ
  continuous_invFun := continuous_splitLift h hJ τ
variable (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v)
theorem splitEquiv_comp (g : GLoc σ J v) :
    splitEquiv h hJ (τ.comp σ) g = dualConj (splitGram hJ τ) (splitEquiv h hJ τ g) := splitHom_comp hJ τ g
def splitEquivIn (β : GL (Fin n) (Fv F v)) : GLoc σ J v ≃ₜ* GL (Fin n) (Fv F v) :=
  (splitEquiv h hJ τ).trans
    { MulAut.conj β⁻¹ with
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
theorem splitEquivIn_apply (β : GL (Fin n) (Fv F v)) (g : GLoc σ J v) :
    splitEquivIn h hJ τ β g = β⁻¹ * splitHom σ J τ g * β := rfl
end Group
section Level
omit [NumberField E] in

def splitLat (τ : E →ₐ[F] Fv F v) (L : Submodule (𝓞 E) (Fin n → E)) :
    Submodule (v.adicCompletionIntegers F) (Fin n → Fv F v) where
  carrier := splitVec τ '' latLoc F L v
  zero_mem' := ⟨0, zero_mem _, funext fun _ => map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y + z, add_mem hy hz, splitVec_add τ y z⟩
  smul_mem' := by
    rintro c _ ⟨y, hy, rfl⟩
    refine ⟨_, (latLoc F L v).smul_mem ⟨_, tmul_mem_intLoc c.2 1⟩ hy, (splitVec_smul τ _ y).trans ?_⟩
    rw [splitProj_tmul]
    simp
    rfl
variable {τ : E →ₐ[F] Fv F v} {L : Submodule (𝓞 E) (Fin n → E)} {β : GL (Fin n) (Fv F v)}
theorem splitIncl_mem_latLoc_iff (h : IsCMExt F E σ) {u : Fin n → Fv F v} :
    splitIncl h τ u ∈ latLoc F L v ↔ u ∈ splitLat τ L := by
  refine ⟨fun hu => ⟨_, hu, splitVec_splitIncl h τ u⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rw [splitIncl_splitVec]
  exact (latLoc F L v).smul_mem ⟨_, splitIdem_mem h τ⟩ hy
variable (τ) in

theorem mem_latLoc_iff_split (h : IsCMExt F E σ) {y : Fin n → Fv F v ⊗[F] E} :
    y ∈ latLoc F L v ↔ splitVec τ y ∈ splitLat τ L ∧ splitVec (τ.comp σ) y ∈ splitLat (τ.comp σ) L := by
  refine ⟨fun hy => ⟨⟨y, hy, rfl⟩, ⟨y, hy, rfl⟩⟩, fun hy => ?_⟩
  rw [← (splitVecEquiv h τ).symm_apply_apply y]
  exact add_mem ((splitIncl_mem_latLoc_iff h).2 hy.1) ((splitIncl_mem_latLoc_iff h).2 hy.2)
theorem mem_splitLat_stdLattice (h : IsCMExt F E σ) {u : Fin n → Fv F v} :
    u ∈ splitLat τ (stdLattice E n) ↔ ∀ i, u i ∈ v.adicCompletionIntegers F := by
  rw [← splitIncl_mem_latLoc_iff h, mem_latLoc_stdLattice]
  simp [mem_intLoc_iff_split h τ, splitIncl]
theorem mem_splitLat_comp_iff (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hL : IsSelfDualAt σ J L v)
    {u' : Fin n → Fv F v} :
    u' ∈ splitLat (τ.comp σ) L ↔ ∀ u ∈ splitLat τ L, u' ⬝ᵥ J.map τ *ᵥ u ∈ v.adicCompletionIntegers F := by
  rw [← splitIncl_mem_latLoc_iff h, hL]
  change (∀ x ∈ latLoc F L v, hLin σ J (Fv F v) _ x ∈ intLoc F E v) ↔ _
  simp only [mem_intLoc_iff_split h τ, splitProj_comp_hLin h hJ, splitProj_hLin σ J τ, splitVec_splitIncl,
    splitVec_splitIncl_comp, Matrix.mulVec_zero, dotProduct_zero, zero_mem, true_and]
  exact ⟨by rintro H _ ⟨x, hx, rfl⟩; exact H x hx, fun H x hx => H _ ⟨x, hx, rfl⟩⟩
omit [NumberField E] in
theorem splitHom_mulVec_mem {g : GLoc σ J v} (hg : g ∈ stabLoc σ J L v) {u : Fin n → Fv F v} (hu : u ∈ splitLat τ L) :
    (splitHom σ J τ g).1 *ᵥ u ∈ splitLat τ L := by
  obtain ⟨y, hy, rfl⟩ := hu
  exact ⟨_, (mem_stabLoc.1 hg y).1 hy, splitVec_matHom_mulVec τ g y⟩
omit [NumberField E] in
theorem splitHom_inv_mulVec (g : GLoc σ J v) (u : Fin n → Fv F v) :
    (splitHom σ J τ g⁻¹).1 *ᵥ ((splitHom σ J τ g).1 *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, map_inv, Units.inv_mul, Matrix.one_mulVec]
omit [NumberField E] in
theorem splitHom_mulVec_inv (g : GLoc σ J v) (u : Fin n → Fv F v) :
    (splitHom σ J τ g).1 *ᵥ ((splitHom σ J τ g⁻¹).1 *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, map_inv, Units.mul_inv, Matrix.one_mulVec]
omit [NumberField E] in

theorem splitHom_mem_stabGL {g : GLoc σ J v} (hg : g ∈ stabLoc σ J L v) : splitHom σ J τ g ∈ stabGL (splitLat τ L) :=
  fun u => ⟨splitHom_mulVec_mem hg, fun hu => splitHom_inv_mulVec (τ := τ) g u ▸ splitHom_mulVec_mem (inv_mem hg) hu⟩
variable (τ) in

theorem mem_stabLoc_iff_splitLat (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hL : IsSelfDualAt σ J L v)
    {g : GLoc σ J v} : g ∈ stabLoc σ J L v ↔ splitHom σ J τ g ∈ stabGL (splitLat τ L) := by
  refine ⟨splitHom_mem_stabGL, fun hg => mem_stabLoc.2 fun y => ?_⟩
  rw [mem_latLoc_iff_split τ h, mem_latLoc_iff_split τ h, splitVec_matHom_mulVec, splitVec_matHom_mulVec,
    mem_splitLat_comp_iff h hJ hL, mem_splitLat_comp_iff h hJ hL]
  refine and_congr (hg _) ⟨fun H u hu => ?_, fun H u hu => ?_⟩
  · rw [← splitHom_mulVec_inv (τ := τ) g u, pairing_splitHom]
    exact H _ ((hg _).2 (by rwa [splitHom_mulVec_inv]))
  · rw [← pairing_splitHom τ g]
    exact H _ ((hg u).1 hu)
omit [NumberField E] in
variable (τ L β) in

def IsSplitBasis : Prop :=
  ∀ u : Fin n → Fv F v, (∀ i, u i ∈ v.adicCompletionIntegers F) ↔ β.1 *ᵥ u ∈ splitLat τ L
variable (τ) in
theorem isSplitBasis_stdLattice (h : IsCMExt F E σ) : IsSplitBasis τ (stdLattice E n) 1 := fun u => by
  rw [Units.val_one, Matrix.one_mulVec, mem_splitLat_stdLattice h]
theorem mem_GLint_iff_mulVec {x : GL (Fin n) (Fv F v)} :
    x ∈ GLint (Fin n) (v.adicCompletionIntegers F).toSubring ↔
      ∀ u : Fin n → Fv F v, (∀ i, u i ∈ v.adicCompletionIntegers F) ↔
        ∀ i, (x.1 *ᵥ u) i ∈ v.adicCompletionIntegers F := by
  have h1 : ∀ i j : Fin n, (Pi.single j 1 : Fin n → Fv F v) i ∈ v.adicCompletionIntegers F := fun i j => by
    by_cases e : i = j
    · subst e; simp
    · simp [e]
  have h2 : ∀ M : Matrix (Fin n) (Fin n) (Fv F v), (∀ i j, M i j ∈ v.adicCompletionIntegers F) →
      ∀ u : Fin n → Fv F v, (∀ i, u i ∈ v.adicCompletionIntegers F) → ∀ i, (M *ᵥ u) i ∈ v.adicCompletionIntegers F :=
    fun M hM u hu i => sum_mem fun j _ => mul_mem (hM i j) (hu j)
  rw [mem_GLint_iff]
  refine ⟨fun H u => ⟨h2 _ H.1 u, fun hu => ?_⟩, fun H => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · have := h2 _ H.2 _ hu
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  · simpa using (H _).1 (h1 · j) i
  · have := (H ((x⁻¹).1 *ᵥ Pi.single j 1)).2 (by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]; exact (h1 · j)) i
    rwa [Matrix.mulVec_single_one] at this
omit [NumberField E] in
theorem IsSplitBasis.mem_iff (hβ : IsSplitBasis τ L β) {u : Fin n → Fv F v} :
    u ∈ splitLat τ L ↔ ∀ i, ((β⁻¹).1 *ᵥ u) i ∈ v.adicCompletionIntegers F := by
  rw [hβ, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
omit [NumberField E] in

theorem IsSplitBasis.iff_mem_GLint (hβ : IsSplitBasis τ L β) {β' : GL (Fin n) (Fv F v)} :
    IsSplitBasis τ L β' ↔ β⁻¹ * β' ∈ GLint (Fin n) (v.adicCompletionIntegers F).toSubring := by
  simp only [mem_GLint_iff_mulVec, IsSplitBasis, hβ.mem_iff, Units.val_mul, Matrix.mulVec_mulVec]
omit [NumberField E] in
theorem IsSplitBasis.mem_stabGL_iff (hβ : IsSplitBasis τ L β) {x : GL (Fin n) (Fv F v)} :
    x ∈ stabGL (splitLat τ L) ↔ β⁻¹ * x * β ∈ GLint (Fin n) (v.adicCompletionIntegers F).toSubring := by
  rw [mul_assoc, ← hβ.iff_mem_GLint]
  refine ⟨fun H u => ?_, fun H u => ?_⟩
  · rw [hβ, Units.val_mul, ← Matrix.mulVec_mulVec]; exact H _
  · rw [hβ.mem_iff, H, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right]
variable (h : IsCMExt F E σ) (hJ : IsHermND σ J)
theorem mem_stabLoc_iff_GLint (hL : IsSelfDualAt σ J L v) (hβ : IsSplitBasis τ L β) {g : GLoc σ J v} :
    g ∈ stabLoc σ J L v ↔ splitEquivIn h hJ τ β g ∈ GLint (Fin n) (v.adicCompletionIntegers F).toSubring :=
  (mem_stabLoc_iff_splitLat τ h hJ hL).trans hβ.mem_stabGL_iff
theorem map_stabLoc (hL : IsSelfDualAt σ J L v) (hβ : IsSplitBasis τ L β) :
    (stabLoc σ J L v).map (splitEquivIn h hJ τ β : GLoc σ J v →* GL (Fin n) (Fv F v)) =
      GLint (Fin n) (v.adicCompletionIntegers F).toSubring := by
  ext x
  obtain ⟨g, rfl⟩ := (splitEquivIn h hJ τ β).surjective x
  rw [← mem_stabLoc_iff_GLint h hJ hL hβ]
  exact Subgroup.mem_map_iff_mem (splitEquivIn h hJ τ β).injective
end Level
section Red
variable {τ : E →ₐ[F] Fv F v} {L : Submodule (𝓞 E) (Fin n → E)} {β : GL (Fin n) (Fv F v)}
omit [NumberField E] in
variable (σ J τ L) in

def stabLocOne : Subgroup (GLoc σ J v) where
  carrier := {g | g ∈ stabLoc σ J L v ∧ ∀ u ∈ splitLat τ L, (splitHom σ J τ g).1 *ᵥ u - u ∈
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) • splitLat τ L}
  one_mem' := ⟨one_mem _, fun u _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, fun u hu => ?_⟩
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← sub_add_sub_cancel _ ((splitHom σ J τ b).1 *ᵥ u)]
    exact add_mem (ha' _ (splitHom_mulVec_mem hb hu)) (hb' u hu)
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, fun u hu => ?_⟩
    have := neg_mem (ha' _ (splitHom_mulVec_mem (inv_mem ha) hu))
    rwa [splitHom_mulVec_inv, neg_sub] at this
omit [NumberField E] in
theorem mem_stabLocOne {g : GLoc σ J v} : g ∈ stabLocOne σ J τ L ↔ g ∈ stabLoc σ J L v ∧ ∀ u ∈ splitLat τ L,
    (splitHom σ J τ g).1 *ᵥ u - u ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) • splitLat τ L := Iff.rfl
omit [NumberField E] in

theorem IsSplitBasis.mem_smul_iff (hβ : IsSplitBasis τ L β) {u : Fin n → Fv F v} :
    u ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) • splitLat τ L ↔
      ∀ i, Valued.v (((β⁻¹).1 *ᵥ u) i) < 1 := by
  constructor
  refine fun hu => Submodule.smul_induction_on (p := fun u => ∀ i, Valued.v (((β⁻¹).1 *ᵥ u) i) < 1) hu
    (fun c hc z hz i => ?_) fun y z hy hz i => ?_
  · rw [Matrix.mulVec_smul]
    change Valued.v ((c : Fv F v) * _) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ.mem_iff.1 hz i)) (mem_maximalIdeal_iff_valued.1 hc)
  · rw [Matrix.mulVec_add]; exact Valuation.map_add_lt _ (hy i) (hz i)
  · intro hu
    have e : u = ∑ i, (⟨_, (hu i).le⟩ : v.adicCompletionIntegers F) • (β.1 *ᵥ Pi.single i 1) := by
      conv_lhs => rw [← Matrix.one_mulVec u, ← β.mul_inv, ← Matrix.mulVec_mulVec,
        ← Finset.univ_sum_single ((β⁻¹).1 *ᵥ u), Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = ((β⁻¹).1 *ᵥ u) i • (β.1 *ᵥ Pi.single i 1)
      rw [← Matrix.mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e]
    refine sum_mem fun i _ => Submodule.smul_mem_smul (mem_maximalIdeal_iff_valued.2 (hu i)) ((hβ _).1 fun j => ?_)
    by_cases e : j = i
    · subst e; simp
    · simp [e]
omit [NumberField E] in

theorem IsSplitBasis.mem_stabLocOne_iff (hβ : IsSplitBasis τ L β) {g : GLoc σ J v} :
    g ∈ stabLocOne σ J τ L ↔
      g ∈ stabLoc σ J L v ∧ ∀ i j, Valued.v (((β⁻¹ * splitHom σ J τ g * β).1 - 1) i j) < 1 := by
  have e : ∀ u, (β⁻¹).1 *ᵥ ((splitHom σ J τ g).1 *ᵥ u - u) =
      ((β⁻¹ * splitHom σ J τ g * β).1 - 1) *ᵥ ((β⁻¹).1 *ᵥ u) := fun u => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_right]
  simp only [mem_stabLocOne, hβ.mem_smul_iff, hβ.mem_iff, e]
  refine and_congr_right fun _ => ⟨fun H i j => ?_, fun H u hu i => ?_⟩
  · have := H (β.1 *ᵥ Pi.single j 1) (fun l => by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      by_cases e : l = j
      · subst e; simp
      · simp [e]) i
    rwa [Matrix.mulVec_mulVec _ (β⁻¹).1, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_single_one] at this
  · refine Valuation.map_sum_lt (Valued.v : Valuation (Fv F v) (WithZero (Multiplicative ℤ))) one_ne_zero fun j _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hu j)) (H i j)
theorem bc_residue_eq_one_iff {y : GL (Fin n) (v.adicCompletionIntegers F)} :
    bc (IsLocalRing.residue (v.adicCompletionIntegers F)) y = 1 ↔
      ∀ i j, Valued.v (((bc (v.adicCompletionIntegers F).subtype y).1 - 1) i j) < 1 := by
  rw [Units.ext_iff, Units.val_one, ← Matrix.map_one (IsLocalRing.residue (v.adicCompletionIntegers F)) (map_zero _)
    (map_one _), ← Matrix.map_one (v.adicCompletionIntegers F).subtype (map_zero _) (map_one _), ← Matrix.ext_iff]
  exact forall₂_congr fun i j => Ideal.Quotient.eq.trans mem_maximalIdeal_iff_valued
variable (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hL : IsSelfDualAt σ J L v) (hβ : IsSplitBasis τ L β)
def stabLocEquiv : stabLoc σ J L v ≃* GL (Fin n) (v.adicCompletionIntegers F) :=
  ((splitEquivIn h hJ τ β).toMulEquiv.subgroupMap (stabLoc σ J L v)).trans
    ((MulEquiv.subgroupCongr (map_stabLoc h hJ hL hβ)).trans
      (MonoidHom.ofInjective (bc_injective (v.adicCompletionIntegers F).subtype_injective)).symm)
theorem bc_stabLocEquiv (k : stabLoc σ J L v) :
    bc (v.adicCompletionIntegers F).subtype (stabLocEquiv h hJ hL hβ k) = splitEquivIn h hJ τ β k :=
  MonoidHom.apply_ofInjective_symm (bc_injective (v.adicCompletionIntegers F).subtype_injective) _
def splitRed : stabLoc σ J L v →* GL (Fin n) (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
  (bc (IsLocalRing.residue _)).comp (stabLocEquiv h hJ hL hβ).toMonoidHom
theorem splitRed_surjective : Function.Surjective (splitRed h hJ hL hβ) :=
  (bc_residue_surjective _).comp (stabLocEquiv h hJ hL hβ).surjective
theorem splitRed_eq_one_iff (k : stabLoc σ J L v) : splitRed h hJ hL hβ k = 1 ↔ k.1 ∈ stabLocOne σ J τ L := by
  rw [hβ.mem_stabLocOne_iff, and_iff_right k.2, ← splitEquivIn_apply h hJ, ← bc_stabLocEquiv h hJ hL hβ]
  exact bc_residue_eq_one_iff
end Red
section Swap
variable {τ : E →ₐ[F] Fv F v} {L : Submodule (𝓞 E) (Fin n → E)} {β : GL (Fin n) (Fv F v)}
  (h : IsCMExt F E σ) (hJ : IsHermND σ J)
theorem dualConj_one_val {K : Type} [Field K] (x : GL (Fin n) K) : (dualConj 1 x).1 = (x⁻¹).1ᵀ := by
  simp only [dualConj_val, inv_one, Units.val_one, one_mul, mul_one]
omit [NumberField E] in

theorem conj_mem_stabLocOne {k g : GLoc σ J v} (hk : k ∈ stabLoc σ J L v) (hg : g ∈ stabLocOne σ J τ L) :
    k * g * k⁻¹ ∈ stabLocOne σ J τ L := by
  refine ⟨mul_mem (mul_mem hk hg.1) (inv_mem hk), fun u hu => ?_⟩
  have h1 := hg.2 _ (splitHom_mulVec_mem (inv_mem hk) hu)
  have h2 : ∀ z ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) • splitLat τ L,
      (splitHom σ J τ k).1 *ᵥ z ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) • splitLat τ L :=
    fun z hz => Submodule.smul_induction_on (p := fun z => (splitHom σ J τ k).1 *ᵥ z ∈ _) hz
      (fun c hc y hy => by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem_smul hc (splitHom_mulVec_mem hk hy))
      fun y z hy hz => by rw [Matrix.mulVec_add]; exact add_mem hy hz
  have h3 := h2 _ h1
  rwa [Matrix.mulVec_sub, splitHom_mulVec_inv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul,
    ← Units.val_mul, ← map_mul, ← map_mul] at h3
omit [NumberField E] in
instance normal_stabLocOne : ((stabLocOne σ J τ L).subgroupOf (stabLoc σ J L v)).Normal :=
  ⟨fun _ hg k => conj_mem_stabLocOne k.2 hg⟩
end Swap
section Ties
end Ties
section Chart
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta GlobalTheory.SplitHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
def chartEmb (hπ : Chart e v π) : D.host.E →ₐ[D.host.F] Fv D.host.F v :=
  { π.comp (incA D) with
    commutes' := fun c => by
      have h1 : incA D (algebraMap D.host.F D.host.E c) =
          algebraMap (AF D.host.F) (AE D) (algebraMap D.host.F (AF D.host.F) c) :=
        (Algebra.TensorProduct.includeRight.commutes c).trans (IsScalarTower.algebraMap_apply _ _ _ c)
      exact (congrArg π h1).trans ((hπ.2.2.1 _).trans ((evFin D.host.F v).commutes c)) }
end Chart
section Inhab
theorem exists_integer_conj_eq_neg (h : IsCMExt F E σ) : ∃ a : 𝓞 E, a ≠ 0 ∧ σ a = -a := by
  obtain ⟨x, hx⟩ := exists_cm_conj_ne h
  obtain ⟨m, hm, he⟩ := exists_integral_multiples ℤ ℚ ({σ x - x} : Finset E)
  refine ⟨⟨m • (σ x - x), he _ (Finset.mem_singleton_self _)⟩, fun e => ?_, ?_⟩
  · exact smul_ne_zero hm (sub_ne_zero.2 hx) (congrArg Subtype.val e)
  · change σ (m • (σ x - x)) = -(m • (σ x - x))
    rw [map_zsmul, map_sub, cm_conj_conj h, ← smul_neg, neg_sub]
theorem one_lt_infinitePlace (h : IsCMExt F E σ) {a : E} (ha0 : a ≠ 0) (ha : σ a = -a) (w : InfinitePlace E) :
    1 < w (1 + 2 * a) := by
  have h2 := h.2.2.2 w.embedding a
  rw [ha, map_neg] at h2
  have h3 : (w.embedding a).re = 0 := by
    have := congrArg Complex.re h2
    rw [Complex.neg_re, Complex.star_def, Complex.conj_re] at this
    linarith
  have h4 : (w.embedding a).im ≠ 0 := fun e => (map_ne_zero _).2 ha0 (Complex.ext h3 e)
  rw [← InfinitePlace.norm_embedding_eq, map_add, map_one, map_mul, map_ofNat, ← Complex.one_lt_normSq_iff,
    Complex.normSq_apply]
  simp [h3, h4]
theorem not_isUnit_of_one_lt {x : 𝓞 E} (hx : ∀ w : InfinitePlace E, 1 < w x) : ¬ IsUnit x := fun hu => by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : E)
  have h2 := isUnit_iff_norm.1 hu
  rw [RingOfIntegers.coe_norm] at h2
  rw [h2, Rat.cast_one, ← Finset.prod_const_one (s := (Finset.univ : Finset (InfinitePlace E)))] at h1
  exact (Finset.prod_lt_prod_of_nonempty (fun _ _ => one_pos)
    (fun w _ => one_lt_pow₀ (hx w) InfinitePlace.mult_pos.ne') Finset.univ_nonempty).ne' h1
theorem exists_split_place (h : IsCMExt F E σ) : ∃ v : HeightOneSpectrum (𝓞 F), Nonempty (E →ₐ[F] Fv F v) := by
  obtain ⟨a, ha0, ha⟩ := exists_integer_conj_eq_neg h
  obtain ⟨s, hs⟩ : ∃ s : 𝓞 E →+* 𝓞 E, ∀ x, (s x : E) = σ x := ⟨RingOfIntegers.mapRingHom (σ : E →+* E), fun _ => rfl⟩
  have hsa : s a = -a := RingOfIntegers.ext ((hs a).trans ha)
  have hlt : ∀ w : InfinitePlace E, 1 < w ((1 + 2 * a : 𝓞 E) : E) :=
    one_lt_infinitePlace h (RingOfIntegers.coe_ne_zero_iff.2 ha0) ha
  obtain ⟨P, hP, hle⟩ := exists_max_ideal_of_mem_nonunits (not_isUnit_of_one_lt hlt)
  have h0 : (1 + 2 * a : 𝓞 E) ≠ 0 := fun e => by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    have := hlt w
    rw [e] at this
    norm_num at this
  have hs1 : s (1 - 2 * a) = 1 + 2 * a := by rw [map_sub, map_one, map_mul, map_ofNat, hsa]; ring
  have hm : 1 - 2 * a ∈ P.comap s := by rwa [Ideal.mem_comap, hs1]
  have := hP.isPrime
  have hb : P ≠ ⊥ := fun e => h0 (by rwa [e, Ideal.mem_bot] at hle)
  have hb' : P.comap s ≠ ⊥ := fun e => h0 (by rw [e, Ideal.mem_bot] at hm; rw [← hs1, hm, map_zero])
  obtain ⟨τ, -⟩ := existsUnique_splitPrime_eq h (w := ⟨P, hP.isPrime, hb⟩) (w' := ⟨P.comap s, inferInstance, hb'⟩)
    (fun e => hP.ne_top ((Ideal.eq_top_iff_one _).2 (by
      have e' : P = P.comap s := congrArg HeightOneSpectrum.asIdeal e
      rw [← e'] at hm
      convert sub_mem hle (P.mul_mem_right a (add_mem hle hm)) using 1
      ring))) rfl
    (HeightOneSpectrum.ext (Ideal.ext fun c => by
      have : s (algebraMap (𝓞 F) (𝓞 E) c) = algebraMap (𝓞 F) (𝓞 E) c :=
        RingOfIntegers.ext ((hs _).trans (σ.commutes (c : F)))
      change s (algebraMap (𝓞 F) (𝓞 E) c) ∈ P ↔ algebraMap (𝓞 F) (𝓞 E) c ∈ P
      rw [this]))
  exact ⟨_, ⟨τ⟩⟩
omit [NumberField F] [NumberField E] in
theorem isHermND_one (σ : E →ₐ[F] E) (n : ℕ) : IsHermND σ (1 : Matrix (Fin n) (Fin n) E) :=
  ⟨fun i j => by by_cases e : i = j <;> simp [Matrix.one_apply, e, eq_comm], by simp⟩
example : ∃ v : HeightOneSpectrum (𝓞 (maximalRealSubfield (CyclotomicField 4 ℚ))),
    Nonempty (CyclotomicField 4 ℚ →ₐ[maximalRealSubfield (CyclotomicField 4 ℚ)] Fv _ v) :=
  haveI : IsCMField (CyclotomicField 4 ℚ) := IsCyclotomicExtension.Rat.isCMField _ (S := {4}) ⟨4, rfl, by norm_num⟩
  exists_split_place (isCMExt_of_isCMField _)
example (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (g : GLoc σ (1 : Matrix (Fin n) (Fin n) E) v) :
    (splitEquiv h (isHermND_one σ n) (τ.comp σ) g).1 = ((splitEquiv h (isHermND_one σ n) τ g)⁻¹).1ᵀ := by
  have e : splitGram (isHermND_one σ n) τ = 1 := Units.ext (Matrix.map_one _ (map_zero τ) (map_one τ))
  rw [splitEquiv_comp, e, dualConj_one_val]
example (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) :
    stabLocOne σ 1 τ (stdLattice E 2) ≠ stabLoc σ (1 : Matrix (Fin 2) (Fin 2) E) (stdLattice E 2) v := fun e => by
  obtain ⟨k, hk⟩ := splitRed_surjective h (isHermND_one σ 2) (isSelfDualAt_stdLattice_one σ v)
    (isSplitBasis_stdLattice τ h) (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp))
  rw [(splitRed_eq_one_iff _ _ _ _ k).2 (e.ge k.2)] at hk
  simpa using congrArg (fun x => x.1 0 1) hk
example (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) :
    stabLoc σ (1 : Matrix (Fin 1) (Fin 1) E) (stdLattice E 1) v ≠ ⊤ := fun e => by
  obtain ⟨p, hp⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (1 : ℤ))
  have h0 : p ≠ 0 := fun e => WithZero.exp_ne_zero (hp.symm.trans ((congrArg _ e).trans (map_zero _)))
  obtain ⟨g, hg⟩ := (splitEquivIn h (isHermND_one σ 1) τ 1).surjective
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![p] (by simpa using h0))
  have h1 := (mem_stabLoc_iff_GLint h (isHermND_one σ 1) (isSelfDualAt_stdLattice_one σ v)
    (isSplitBasis_stdLattice τ h)).1 (e ▸ Subgroup.mem_top g)
  rw [hg] at h1
  have h2 : Valued.v p ≤ 1 := (mem_GLint_iff.1 h1).1 0 0
  rw [hp, ← WithZero.exp_zero, WithZero.exp_le_exp] at h2
  omega
end Inhab
end GlobalTheory.AdelicU
end


