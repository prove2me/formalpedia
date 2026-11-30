-- Prove2me | solution 1 for GlobalTheory.TamUnf.tam_unfold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:38:59.187135+00:00
-- url     : https://prove2.me/submissions/98fb3c72-e0cc-49a6-b679-40efacbbde5e

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_89.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicRealizationStatement
import Definitions.hex_5b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfAdjointLevelMatrixStatement
import Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSpecialUnitaryMemStatement
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSpecialUnitaryStatement
import Definitions.hex_f3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHatStatement
import Definitions.hex_cd.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryTamagawaMeasure
import Theorems.hex_8b.hex_8d.Thm_GlobalTheory_TamUnf_stab_open_compact
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_36.hex_4d.Thm_GlobalTheory_LocGlob_ratM_mul
import Theorems.hex_c2.hex_63.Thm_GlobalTheory_LocGlob_ratM_mulVec_fv
import Theorems.hex_01.hex_05.Thm_GlobalTheory_LocGlob_ratM_one
import Theorems.hex_1f.hex_ab.Thm_GlobalTheory_SUCount_conj_mem_congSU
import Theorems.hex_81.hex_dd.Thm_GlobalTheory_SUCount_discrete_inReal
import Theorems.hex_8a.hex_f9.Thm_GlobalTheory_SUCount_isSA_toAd
import Theorems.hex_09.hex_48.Thm_GlobalTheory_SUCount_rat_of_isSA
import Theorems.hex_c7.hex_c0.Thm_GlobalTheory_SUVol_TamModel_mem_ratStab_of
import Theorems.hex_92.hex_51.Thm_GlobalTheory_SUVol_embGL_mem_realSU
import Theorems.hex_52.hex_9b.Thm_GlobalTheory_T_exists_rational_special_unitary
import Theorems.hex_71.hex_f8.Thm_GlobalTheory_T_rational_special_unitary_mem
import Theorems.hex_37.hex_0f.Thm_GlobalTheory_T_self_adjoint_level_matrix
import Theorems.hex_e3.hex_5f.Thm_GlobalTheory_T_special_unitary_adelic_realization
import Theorems.hex_a8.hex_b7.Thm_GlobalTheory_T_stabilizer_lattice_iff_hat
import Theorems.hex_b3.hex_a6.Thm_GlobalTheory_TamUnf_exists_haar_prod
import Theorems.hex_fc.hex_86.Thm_GlobalTheory_UCls_Model_ratM_mul
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_UCls_Model_ratM_one
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_UCls_isKM_one
import Theorems.hex_77.hex_d7.Thm_GlobalTheory_UCls_selfDual_latOf_translate
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
import Theorems.hex_3e.hex_05.Thm_GlobalTheory_countable_of_discrete_subgroup
import Theorems.hex_fe.hex_54.Thm_GlobalTheory_exists_isFundamentalDomain_subgroup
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
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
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
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal Pointwise
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamUnf
open scoped GlobalTheory.GaugeEx
set_option maxHeartbeats 1000000
namespace GlobalTheory.TamUnf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (Ψ : Finset (E →+* ℂ)) [MeasurableSpace (realSU Ψ G)] [BorelSpace (realSU Ψ G)] (θ : Ψ → (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E →+* ℂ)) (ν : Measure (Ψ → Fin r → Fin r → ℂ)) (μ₀ : Measure (realSU Ψ G)) (J : Type) (s : J → Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)) (c : ℝ≥0∞), SelfDualLat G Λ → (∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) → (∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ)) → μ₀.IsHaarMeasure → HasDensityOne (realSU Ψ G) μ₀ ν → IsSReps G (Λ : Set (Fin r → E)) 1 s → c ≠ 0 → c ≠ ⊤ → ∃ (μ : Measure (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)) (𝓕 : Set (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)), μ.IsHaarMeasure ∧ Tendsto (fun ε : ℝ => μ {h | h ∈ stabSet (IsCMField.complexConj E).toAlgHom Gᵀ Λ ∧ ∀ ρ a b, ‖infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) h.1 a b - (1 : Matrix (Fin r) (Fin r) ℂ) a b‖ < ε} / ν (tanBall Ψ r ε)) (𝓝[>] 0) (𝓝 c) ∧ IsFundamentalDomain ((SURat (IsCMField.complexConj E).toAlgHom Gᵀ).subgroupOf (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)) 𝓕 μ ∧ μ 𝓕 = (∑' j, covolume (inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s j))) (realSU Ψ G) μ₀) * c := by
  intro E _ _ _ r G Λ Ψ _ _ θ ν μ₀ J s c hL hΨ hθ hμ₀ hdens hs hc0 hct
  classical
  obtain ⟨e, he⟩ := GlobalTheory.T.special_unitary_adelic_realization E r G Ψ θ (fun a b => hL.1 a b) hL.2.1 hΨ hθ
  obtain ⟨hKo, hKc⟩ := stab_open_compact E r G Λ hL.2.2.1 hL.2.2.2.1
  obtain ⟨hSA, hSA'⟩ := GlobalTheory.T.self_adjoint_level_matrix E r G
  let mat : finSU (IsCMField.complexConj E).toAlgHom Gᵀ → Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E) :=
    fun k => ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ k.1 :
      GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
      Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E))
  have mat_mul : ∀ a b, mat (a * b) = mat a * mat b := fun a b => rfl
  have mat_one : mat 1 = 1 := rfl
  have mat_inj : Function.Injective mat := fun a b h => Subtype.ext (Subtype.ext (Units.ext h))
  let Ks : Subgroup (finSU (IsCMField.complexConj E).toAlgHom Gᵀ) :=
    { carrier := {k | GlobalTheory.Mem.Vol.StabHat (maximalRealSubfield E) (Λ : Set (Fin r → E)) (mat k)}
      one_mem' := fun y => by rw [mat_one, Matrix.one_mulVec]
      mul_mem' := fun {a b} ha hb y => by
        rw [mat_mul, ← Matrix.mulVec_mulVec]
        exact (hb y).trans (ha _)
      inv_mem' := fun {a} ha y => by
        refine Iff.trans ?_ (ha _).symm
        rw [Matrix.mulVec_mulVec, ← mat_mul, mul_inv_cancel, mat_one, Matrix.one_mulVec] }
  have hKs : ∀ k, k ∈ Ks ↔ IsKM (IsCMField.complexConj E) G (Λ : Set (Fin r → E)) 1 (mat k) :=
    fun k => (GlobalTheory.T.stabilizer_lattice_iff_hat E r G Λ (mat k) (hSA k)).symm

  choose t ht using fun j => hSA' (s j) (hs.1 j)

  have hdisc : ∀ j, DiscreteTopology (inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s j))) := by
    intro j
    obtain ⟨L', hL', -, hsd⟩ := GlobalTheory.UCls.selfDual_latOf_translate E r G Λ (s j) hL (hs.1 j).1
    exact GlobalTheory.SUCount.discrete_inReal hΨ G _ L' hsd.2.2.1 hsd.2.2.2.1 fun γ hγ y hy => by
      rw [← SetLike.mem_coe, hL'] at hy ⊢
      have := (hγ.2.2 _).2 hy
      rw [GlobalTheory.LocGlob.ratM_mulVec_fv] at this
      exact this
  have hD : ∀ j, ∃ D : Set (realSU Ψ G), MeasurableSet D ∧
      (∀ x, ∃! g : inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s j)), g • x ∈ D) ∧
      ∀ μ : Measure (realSU Ψ G), IsFundamentalDomain (inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s j))) D μ :=
    fun j => by
      haveI := hdisc j
      exact GlobalTheory.exists_isFundamentalDomain_subgroup _
  choose D hDm hDu hDf using hD

  have hsame : ∀ i j (a b : finSU (IsCMField.complexConj E).toAlgHom Gᵀ) (δ : Matrix (Fin r) (Fin r) E),
      (t i)⁻¹ * a ∈ Ks → (t j)⁻¹ * b ∈ Ks → IsSA G (GlobalTheory.UCls.ratM (maximalRealSubfield E) δ) →
      mat b = GlobalTheory.UCls.ratM (maximalRealSubfield E) δ * mat a → i = j := by
    intro i j a b δ ha hb hδ hab
    set k0 := ((t i)⁻¹ * a) * ((t j)⁻¹ * b)⁻¹ with hk0
    have hk0K : k0 ∈ Ks := mul_mem ha (inv_mem hb)
    refine hs.2.1 i j ⟨δ, hδ, mat k0, (hKs k0).1 hk0K, (hSA k0).2, ?_⟩
    have hti : mat (t i) = s i := ht i
    have htj : mat (t j) = s j := ht j
    have e1 : t j = b * ((t j)⁻¹ * b)⁻¹ := by group
    have e2 : mat a = mat (t i) * mat ((t i)⁻¹ * a) := by rw [← mat_mul]; congr 1; group
    calc s j = mat (t j) := htj.symm
      _ = mat (b * ((t j)⁻¹ * b)⁻¹) := congrArg mat e1
      _ = mat b * mat ((t j)⁻¹ * b)⁻¹ := mat_mul _ _
      _ = GlobalTheory.UCls.ratM (maximalRealSubfield E) δ * mat (t i) * (mat ((t i)⁻¹ * a) * mat ((t j)⁻¹ * b)⁻¹) := by
        rw [hab, e2]; simp only [Matrix.mul_assoc]
      _ = GlobalTheory.UCls.ratM (maximalRealSubfield E) δ * s i * mat k0 := by rw [hti, hk0, mat_mul ((t i)⁻¹ * a)]
  haveI : SecondCountableTopology (finSU (IsCMField.complexConj E).toAlgHom Gᵀ) :=
    TopologicalSpace.Subtype.secondCountableTopology _

  have hJc : Countable J := by
    have hdis : (Set.univ : Set J).PairwiseDisjoint fun j => t j • (Ks : Set (finSU (IsCMField.complexConj E).toAlgHom Gᵀ)) := by
      intro i _ j _ hij
      refine Set.disjoint_left.2 fun k hki hkj => hij ?_
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hki hkj
      exact hsame i j k k 1 hki hkj (by rw [GlobalTheory.SUVol.ratM_one]; exact ⟨(isKM_one _ G (Λ : Set (Fin r → E)) 1).1, det_one⟩) (by rw [GlobalTheory.SUVol.ratM_one, Matrix.one_mul])
    have := hdis.countable_of_isOpen (fun j _ => hKo.smul (t j)) (fun j _ => ⟨t j * 1, Set.smul_mem_smul_set (Ks.one_mem)⟩)
    exact Set.countable_univ_iff.1 this

  have ht' : ∀ j, mat (t j) = s j := ht
  haveI : LocallyCompactSpace (finSU (IsCMField.complexConj E).toAlgHom Gᵀ) :=
    hKc.locallyCompactSpace_of_mem_nhds_of_group (hKo.mem_nhds Ks.one_mem)
  obtain ⟨μ, hμH, hμ⟩ := exists_haar_prod (K := (Ks : Set (finSU (IsCMField.complexConj E).toAlgHom Gᵀ)))
    μ₀ e hKo hKc Ks.one_mem hc0 hct

  have hinf : ∀ (γ : SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ) (δ : GL (Fin r) E),
      (∀ ρ : Ψ, infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) γ.1 = (δ : Matrix (Fin r) (Fin r) E).map ρ.1) →
      ((e γ).1 : Ψ → GL (Fin r) ℂ) = embGL Ψ r δ :=
    fun γ δ h => funext fun ρ => Units.ext (((he γ).1 ρ).trans (h ρ))
  have hfin : ∀ (γ : SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ) (δ : Matrix (Fin r) (Fin r) E),
      finMat (IsCMField.complexConj E).toAlgHom Gᵀ γ.1 = GlobalTheory.UCls.ratM (maximalRealSubfield E) δ →
      mat (e γ).2 = GlobalTheory.UCls.ratM (maximalRealSubfield E) δ :=
    fun γ δ h => ((he γ).2).trans h

  let P : J → Set (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ) :=
    fun j => e ⁻¹' (D j ×ˢ (t j • (Ks : Set (finSU (IsCMField.complexConj E).toAlgHom Gᵀ))))
  have hPm : ∀ j, MeasurableSet (P j) := fun j =>
    e.continuous.measurable ((hDm j).prod (hKo.smul (t j)).measurableSet)
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => hij ?_
    have h1 := hi.2
    have h2 := hj.2
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at h1 h2
    exact hsame i j (e x).2 (e x).2 1 h1 h2
      (by rw [GlobalTheory.SUVol.ratM_one]; exact ⟨(isKM_one _ G (Λ : Set (Fin r → E)) 1).1, det_one⟩)
      (by rw [GlobalTheory.SUVol.ratM_one, Matrix.one_mul])

  have hex : ∀ x : SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ,
      ∃ g : (SURat (IsCMField.complexConj E).toAlgHom Gᵀ).subgroupOf (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ),
        g • x ∈ ⋃ j, P j := by
    intro x
    obtain ⟨j, δ, hδ, k, hk, hkd, hg⟩ := hs.2.2 _ (hSA (e x).2)
    obtain ⟨hδ1, hδ2⟩ := GlobalTheory.SUCount.rat_of_isSA hδ
    obtain ⟨δg, rfl⟩ : IsUnit δ := (Matrix.isUnit_iff_isUnit_det δ).2 (hδ1 ▸ isUnit_one)
    have hδs : δg ∈ GlobalTheory.SUCount.ratSU G := ⟨hδ1, hδ2⟩
    obtain ⟨γ₀, hγ₀, -, hγ₀f⟩ := GlobalTheory.T.exists_rational_special_unitary E r G Ψ θ hθ _ (GlobalTheory.SUCount.isSA_toAd (inv_mem hδs))
    obtain ⟨kH, hkH⟩ := hSA' k ⟨hk.1, hkd⟩
    have hkH' : mat kH = k := hkH
    have hkK : kH ∈ Ks := (hKs kH).2 (hkH' ▸ hk)
    have hy : (e (γ₀ * x)).2 = t j * kH := by
      apply mat_inj
      calc mat (e (γ₀ * x)).2 = mat ((e γ₀).2 * (e x).2) := by rw [map_mul]; rfl
        _ = mat (e γ₀).2 * mat (e x).2 := mat_mul _ _
        _ = GlobalTheory.UCls.ratM (maximalRealSubfield E) ((δg⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *
            (GlobalTheory.UCls.ratM (maximalRealSubfield E) (δg : Matrix (Fin r) (Fin r) E) * s j * k) := by
          rw [hfin γ₀ _ hγ₀f, ← hg]
        _ = s j * k := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← GlobalTheory.SUVol.ratM_mul, Units.inv_mul, GlobalTheory.SUVol.ratM_one,
            Matrix.one_mul]
        _ = mat (t j * kH) := by rw [mat_mul, ht' j, hkH']
    obtain ⟨β, hβ, -⟩ := hDu j (e (γ₀ * x)).1
    obtain ⟨β', hβ', hβe⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 β.2)
    have hβs : β' ∈ GlobalTheory.SUCount.ratSU G := ⟨hβ'.1, hβ'.2.1⟩
    obtain ⟨γ₁, hγ₁, hγ₁i, hγ₁f⟩ := GlobalTheory.T.exists_rational_special_unitary E r G Ψ θ hθ _ (GlobalTheory.SUCount.isSA_toAd hβs)
    refine ⟨⟨γ₁ * γ₀, mul_mem hγ₁ hγ₀⟩, Set.mem_iUnion.2 ⟨j, ?_, ?_⟩⟩
    · have e1 : (e ((γ₁ * γ₀) * x)).1 = β • (e (γ₀ * x)).1 := by
        rw [mul_assoc, map_mul, Prod.fst_mul, Subgroup.smul_def, smul_eq_mul]
        congr 1
        exact Subtype.ext ((hinf γ₁ β' hγ₁i).trans hβe)
      show (e ((γ₁ * γ₀) * x)).1 ∈ D j
      rw [e1]; exact hβ
    · show (e ((γ₁ * γ₀) * x)).2 ∈ t j • (Ks : Set (finSU (IsCMField.complexConj E).toAlgHom Gᵀ))
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mul_assoc, map_mul, Prod.snd_mul, hy]
      have hc : (t j)⁻¹ * (e γ₁).2 * t j ∈ Ks := by
        rw [hKs]
        have hT : ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ (t j).1 :
            GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
            Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) = s j := ht j
        have hmem := GlobalTheory.SUCount.conj_mem_congSU (G := G) (L := (Λ : Set (Fin r → E)))
          (t := HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ (t j).1)
          (by rw [hT]; exact hs.1 j) (β := β') (by rw [hT]; exact hβ')
        have e2 : mat ((t j)⁻¹ * (e γ₁).2 * t j) = mat (t j)⁻¹ * mat (e γ₁).2 * mat (t j) := rfl
        rw [e2, hfin γ₁ _ hγ₁f]
        exact hmem.1
      have e3 : (t j)⁻¹ * ((e γ₁).2 * (t j * kH)) = (t j)⁻¹ * (e γ₁).2 * t j * kH := by
        simp only [mul_assoc]
      rw [e3]
      exact mul_mem hc hkK

  have huniq : ∀ (a : SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)
      (η : (SURat (IsCMField.complexConj E).toAlgHom Gᵀ).subgroupOf (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)),
      a ∈ ⋃ j, P j → η • a ∈ ⋃ j, P j → η = 1 := by
    intro a η ha hηa
    obtain ⟨i, hai⟩ := Set.mem_iUnion.1 ha
    obtain ⟨j, hbj⟩ := Set.mem_iUnion.1 hηa
    have hak := hai.2
    have hbk := hbj.2
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hak hbk
    obtain ⟨δ, hδ, hδi, hδf⟩ := GlobalTheory.T.rational_special_unitary_mem E r G Ψ θ hΨ hθ η.1 η.2
    have hηa' : η • a = η.1 * a := rfl
    have hmat : mat (e (η • a)).2 = GlobalTheory.UCls.ratM (maximalRealSubfield E) δ * mat (e a).2 := by
      calc mat (e (η • a)).2 = mat ((e η.1).2 * (e a).2) := by rw [hηa', map_mul]; rfl
        _ = _ := by rw [mat_mul, hfin η.1 δ hδf]
    obtain rfl := hsame i j (e a).2 (e (η • a)).2 δ hak hbk hδ hmat
    obtain ⟨hδ1, hδ2⟩ := GlobalTheory.SUCount.rat_of_isSA hδ
    obtain ⟨δg, rfl⟩ : IsUnit δ := (Matrix.isUnit_iff_isUnit_det δ).2 (hδ1 ▸ isUnit_one)
    have hst : δg ∈ ratStab G (Λ : Set (Fin r → E)) (s i) := by
      refine GlobalTheory.SUVol.TamModel.mem_ratStab_of G _ (s i) (mat (((t i)⁻¹ * (e (η • a)).2) * ((t i)⁻¹ * (e a).2)⁻¹))
        δg hδ1 hδ2 ((hKs _).1 (mul_mem hbk (inv_mem hak))) ?_
      rw [← ht' i, ← mat_mul]
      have e4 : t i * ((t i)⁻¹ * (e (η • a)).2 * ((t i)⁻¹ * (e a).2)⁻¹) = (e (η • a)).2 * ((e a).2)⁻¹ * t i := by
        simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      rw [e4, mat_mul, mat_mul, hmat, Matrix.mul_assoc _ (mat (e a).2), ← mat_mul, mul_inv_cancel, mat_one,
        Matrix.mul_one]
    have hβmem : (⟨embGL Ψ r δg, embGL_mem_realSU Ψ G δg hδ1 hδ2⟩ : realSU Ψ G) ∈
        inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s i)) :=
      Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨δg, hst, rfl⟩)
    have hreal : (e (η • a)).1 = (⟨_, hβmem⟩ : inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s i))) • (e a).1 := by
      rw [hηa', map_mul, Prod.fst_mul, Subgroup.smul_def, smul_eq_mul]
      congr 1
      exact Subtype.ext (hinf η.1 δg hδi)
    obtain ⟨g0, -, hg0u⟩ := hDu i (e a).1
    have hβ1 : (⟨_, hβmem⟩ : inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s i))) = 1 :=
      (hg0u _ (by show _ ∈ D i; rw [← hreal]; exact hbj.1)).trans
        (hg0u 1 (by show (1 : inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s i))) • (e a).1 ∈ D i; rw [one_smul]; exact hai.1)).symm
    have hemb : embGL Ψ r δg = 1 := congrArg (fun b : inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s i)) =>
      ((b : realSU Ψ G) : Ψ → GL (Fin r) ℂ)) hβ1
    have hδ1' : δg = 1 := by
      obtain ⟨τ0, hτ0⟩ : ∃ τ : E →+* ℂ, τ ∈ Ψ := by
        let τ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
        by_cases h : τ ∈ Ψ
        · exact ⟨τ, h⟩
        · exact ⟨_, by_contra fun h' => h ((hΨ τ).2 h')⟩
      have h1 := congrArg (fun g : Ψ → GL (Fin r) ℂ => ((g ⟨τ0, hτ0⟩ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) hemb
      have h2 : (δg : Matrix (Fin r) (Fin r) E).map τ0 = (1 : Matrix (Fin r) (Fin r) E).map τ0 := by
        rw [Matrix.map_one _ (map_zero τ0) (map_one τ0)]
        exact h1
      exact Units.ext (Matrix.map_injective τ0.injective h2)
    subst hδ1'
    have hη1 : e η.1 = 1 := by
      refine Prod.ext ?_ ?_
      · exact Subtype.ext ((hinf η.1 1 hδi).trans (map_one _))
      · apply mat_inj
        rw [hfin η.1 _ hδf, Units.val_one, GlobalTheory.SUVol.ratM_one, Prod.snd_one, mat_one]
    exact Subtype.ext (by simpa using e.injective (hη1.trans (map_one e).symm))

  have hF : IsFundamentalDomain ((SURat (IsCMField.complexConj E).toAlgHom Gᵀ).subgroupOf
      (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)) (⋃ j, P j) μ := by
    refine IsFundamentalDomain.mk' (MeasurableSet.iUnion hPm).nullMeasurableSet fun x => ?_
    obtain ⟨g, hg⟩ := hex x
    refine ⟨g, hg, fun g' hg' => mul_inv_eq_one.1 (huniq _ (g' * g⁻¹) hg ?_)⟩
    rwa [mul_smul, inv_smul_smul]

  have hμF : μ (⋃ j, P j) = (∑' j, covolume (inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s j))) (realSU Ψ G) μ₀) * c := by
    rw [measure_iUnion hPd hPm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun j => ?_
    rw [hμ _ (hDm j) (t j)]
    haveI := hdisc j
    haveI := GlobalTheory.countable_of_discrete_subgroup (inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s j)))
    rw [(hDf j μ₀).covolume_eq_volume]

  have hgB : ∀ ε : ℝ, MeasurableSet (grpBall (realSU Ψ G) ε) := fun ε => by
    refine IsOpen.measurableSet ?_
    have : grpBall (realSU Ψ G) ε = ⋂ τ : Ψ, ⋂ a : Fin r, ⋂ b : Fin r, {g : realSU Ψ G |
        ‖((g.1 τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) a b - (1 : Matrix (Fin r) (Fin r) ℂ) a b‖ < ε} := by
      ext g; simp [grpBall]
    rw [this]
    refine isOpen_iInter_of_finite fun τ => isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
    refine isOpen_lt (Continuous.norm (Continuous.sub ?_ continuous_const)) continuous_const
    exact (continuous_apply b).comp ((continuous_apply a).comp
      ((Units.continuous_val (M := Matrix (Fin r) (Fin r) ℂ)).comp ((continuous_apply τ).comp continuous_subtype_val)))
  have hT : ∀ ε : ℝ, μ {h | h ∈ stabSet (IsCMField.complexConj E).toAlgHom Gᵀ Λ ∧ ∀ ρ a b,
      ‖infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) h.1 a b - (1 : Matrix (Fin r) (Fin r) ℂ) a b‖ < ε} =
      μ₀ (grpBall (realSU Ψ G) ε) * c := by
    intro ε
    have : {h | h ∈ stabSet (IsCMField.complexConj E).toAlgHom Gᵀ Λ ∧ ∀ ρ a b,
        ‖infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) h.1 a b - (1 : Matrix (Fin r) (Fin r) ℂ) a b‖ < ε} =
        e ⁻¹' (grpBall (realSU Ψ G) ε ×ˢ ((1 : finSU (IsCMField.complexConj E).toAlgHom Gᵀ) •
          (Ks : Set (finSU (IsCMField.complexConj E).toAlgHom Gᵀ)))) := by
      ext h
      rw [one_smul, Set.mem_preimage, Set.mem_prod, and_comm]
      refine and_congr ?_ ?_
      · show GlobalTheory.Mem.Vol.StabHat (maximalRealSubfield E) (Λ : Set (Fin r → E)) (finMat (IsCMField.complexConj E).toAlgHom Gᵀ h.1) ↔
          GlobalTheory.Mem.Vol.StabHat (maximalRealSubfield E) (Λ : Set (Fin r → E)) (mat (e h).2)
        rw [show mat (e h).2 = finMat (IsCMField.complexConj E).toAlgHom Gᵀ h.1 from (he h).2]
      · show (∀ ρ a b, ‖infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) h.1 a b -
            (1 : Matrix (Fin r) (Fin r) ℂ) a b‖ < ε) ↔
          ∀ τ a b, ‖(((e h).1.1 τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) a b - (1 : Matrix (Fin r) (Fin r) ℂ) a b‖ < ε
        simp only [(he h).1]
    rw [this, hμ _ (hgB ε) 1]
  have hd : Tendsto (fun ε : ℝ => μ₀ (grpBall (realSU Ψ G) ε) / ν (tanBall Ψ r ε)) (𝓝[>] 0) (𝓝 1) := hdens
  refine ⟨μ, ⋃ j, P j, hμH, ?_, hF, hμF⟩
  have h1 := ENNReal.Tendsto.const_mul hd (Or.inr hct) (a := c)
  rw [mul_one] at h1
  refine h1.congr fun ε => ?_
  rw [hT ε, mul_comm (μ₀ _) c, mul_div_assoc]
end GlobalTheory.TamUnf
