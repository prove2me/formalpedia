-- Prove2me | Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:05:13.406193+00:00
-- url     : https://prove2.me/theorems/4a3f5a6d-3e84-5172-aa9d-d54c3a31951b
-- title:
--   Inner Eq Zero Of Not UEquiv
-- statement:
--   Definitions and structural lemmas for Inner Eq Zero Of Not UEquiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/InnerEqZeroOfNotUEquiv.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_a2.hex_02.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_isIrredSubrep_iff
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_f2.hex_0a.Thm_GlobalTheory_OpTrace_IsUnitaryRep_inner_apply_left
import Theorems.hex_e8.hex_b9.Thm_GlobalTheory_OpTrace_isUnitaryRep_charRep
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_cf.hex_30.Thm_GlobalTheory_hilbert_schur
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.AutMult
section Hom
variable {G G' H H' K K' : Type} [Group G] [Group G'] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
structure IsIrrUnitary [TopologicalSpace G] (π : G →* (H →L[ℂ] H)) : Prop where

  complete : CompleteSpace H

  unitary : IsUnitaryRep π

  irred : IsTopIrreducible π
def homIn (π : G →* (H →L[ℂ] H)) (ρ : G →* (K →L[ℂ] K)) (U : Submodule ℂ K) : Submodule ℂ (H →L[ℂ] K) where
  carrier := {T | (∀ x, T x ∈ U) ∧ ∀ g x, T (π g x) = ρ g (T x)}
  add_mem' := fun h h' => ⟨fun x => U.add_mem (h.1 x) (h'.1 x), fun g x => by simp [h.2 g x, h'.2 g x]⟩
  zero_mem' := ⟨fun _ => U.zero_mem, fun g x => by simp⟩
  smul_mem' := fun c _ h => ⟨fun x => U.smul_mem c (h.1 x), fun g x => by simp [h.2 g x]⟩
def multIn (π : G →* (H →L[ℂ] H)) (ρ : G →* (K →L[ℂ] K)) (U : Submodule ℂ K) : Cardinal := Module.rank ℂ (homIn π ρ U)
def UEquiv (π : G →* (H →L[ℂ] H)) (ρ : G →* (K →L[ℂ] K)) : Prop := ∃ e : H ≃ₗᵢ[ℂ] K, ∀ g x, e (π g x) = ρ g (e x)
def IsCopy (π : G →* (H →L[ℂ] H)) (ρ : G →* (K →L[ℂ] K)) (W : Submodule ℂ K) : Prop :=
  ∃ hW : IsSubrep ρ W, UEquiv π hW.rep
def isoPart (π : G →* (H →L[ℂ] H)) (ρ : G →* (K →L[ℂ] K)) (U : Submodule ℂ K) : Submodule ℂ K :=
  (⨆ T ∈ homIn π ρ U, LinearMap.range (T : H →ₗ[ℂ] K)).topologicalClosure
def IsIsotypic (π : G →* (H →L[ℂ] H)) (ρ : G →* (K →L[ℂ] K)) : Prop := isoPart π ρ ⊤ = ⊤
variable {π : G →* (H →L[ℂ] H)} {π' : G →* (H' →L[ℂ] H')} {ρ : G →* (K →L[ℂ] K)} {ρ' : G →* (K' →L[ℂ] K')}
  {U U' W : Submodule ℂ K} {T T' : H →L[ℂ] K}
theorem mem_homIn_top : T ∈ homIn π ρ ⊤ ↔ ∀ g x, T (π g x) = ρ g (T x) := and_iff_right fun _ => trivial
theorem multIn_eq_zero_iff : multIn π ρ U = 0 ↔ homIn π ρ U = ⊥ := Submodule.rank_eq_zero
variable (π) in

def homInEquiv (hU : IsSubrep ρ U) : homIn π ρ U ≃ₗ[ℂ]
    ContIntertwiningMap (.ofMonoidHom π : ContRepresentation ℂ G H) (.ofMonoidHom hU.rep : ContRepresentation ℂ G U) where
  toFun T := ⟨T.1.codRestrict U T.2.1, fun g => ContinuousLinearMap.ext fun x => Subtype.ext (T.2.2 g x)⟩
  invFun f := ⟨U.subtypeL ∘L f.toContinuousLinearMap, fun x => (f.toContinuousLinearMap x).2,
    fun g x => congrArg Subtype.val (DFunLike.congr_fun (f.isIntertwining' g) x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem UEquiv.refl (π : G →* (H →L[ℂ] H)) : UEquiv π π := ⟨.refl ℂ H, fun _ _ => rfl⟩
theorem UEquiv.symm (h : UEquiv π ρ) : UEquiv ρ π :=
  let ⟨e, he⟩ := h
  ⟨e.symm, fun g x => e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])⟩
theorem UEquiv.trans (h : UEquiv π ρ) (h' : UEquiv ρ ρ') : UEquiv π ρ' :=
  let ⟨e, he⟩ := h
  let ⟨e', he'⟩ := h'
  ⟨e.trans e', fun g x => by simp [he, he']⟩
theorem UEquiv.comp (h : UEquiv π ρ) (j : G' →* G) : UEquiv (π.comp j) (ρ.comp j) := h.imp fun _ he g => he (j g)
theorem isSubrep_comp {j : G' →* G} (hj : Function.Surjective j) : IsSubrep (ρ.comp j) U ↔ IsSubrep ρ U :=
  and_congr_right fun _ => (hj.forall (p := fun g => ∀ v ∈ U, ρ g v ∈ U)).symm
theorem UEquiv.isTopIrreducible (h : UEquiv π ρ) (hπ : IsTopIrreducible π) : IsTopIrreducible ρ := by
  obtain ⟨e, he⟩ := h
  have := hπ.1
  refine ⟨e.injective.nontrivial, fun W hW => ?_⟩
  have hs := Submodule.comap_injective_of_surjective (f := (e.toLinearEquiv : H →ₗ[ℂ] K)) e.surjective
  exact (hπ.2 (W.comap (e.toLinearEquiv : H →ₗ[ℂ] K)) ⟨hW.1.preimage e.continuous, fun g x hx =>
    show e (π g x) ∈ W from he g x ▸ hW.2 g _ hx⟩).imp
    (fun h => hs (h.trans (by simp))) fun h => hs (h.trans (by simp))
theorem IsCopy.isIrredSubrep (h : IsCopy π ρ W) (hπ : IsTopIrreducible π) : IsIrredSubrep ρ W :=
  let ⟨hW, e⟩ := h
  hW.isIrredSubrep_iff.2 (e.isTopIrreducible hπ)
theorem isCopy_iff [CompleteSpace H] : IsCopy π ρ W ↔
    ∃ e : H →ₗᵢ[ℂ] K, (∀ g x, e (π g x) = ρ g (e x)) ∧ LinearMap.range e.toLinearMap = W := by
  constructor
  · rintro ⟨hW, e, he⟩
    refine ⟨W.subtypeₗᵢ.comp e.toLinearIsometry, fun g x => congrArg Subtype.val (he g x), le_antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (e x).2
    · exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  · rintro ⟨e, he, rfl⟩
    refine ⟨⟨e.isometry.isClosedEmbedding.isClosed_range, ?_⟩, e.equivRange, fun g x => Subtype.ext (he g x)⟩
    rintro g _ ⟨x, rfl⟩
    exact ⟨π g x, he g x⟩
theorem apply_mem_isoPart (hT : T ∈ homIn π ρ U) (x : H) : T x ∈ isoPart π ρ U :=
  Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem hT ⟨x, rfl⟩))
theorem IsIsotypic.refl (π : G →* (H →L[ℂ] H)) : IsIsotypic π π :=
  eq_top_iff.2 fun x _ => apply_mem_isoPart (T := .id ℂ H) (mem_homIn_top.2 fun _ _ => rfl) x
variable (H) in
open Classical in

def unitVec : H := if h : ∃ x : H, ‖x‖ = 1 then h.choose else 0
variable (H) in

theorem norm_unitVec [Nontrivial H] : ‖unitVec H‖ = 1 := by
  have h : ∃ x : H, ‖x‖ = 1 := exists_norm_eq H zero_le_one
  rw [unitVec, dif_pos h]
  exact h.choose_spec
variable (H K) in

def beForm : (H →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] K) →ₛₗ[starRingEnd ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun T T' => ⟪T' (unitVec H), T (unitVec H)⟫_ℂ)
    (fun _ _ _ => inner_add_right _ _ _) (fun _ _ _ => inner_smul_right _ _ _)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => inner_smul_left _ _ _)
abbrev be (T T' : H →L[ℂ] K) : ℂ := beForm H K T T'
theorem be_def (T T' : H →L[ℂ] K) : be T T' = ⟪T' (unitVec H), T (unitVec H)⟫_ℂ := rfl
theorem be_self (T : H →L[ℂ] K) : be T T = (‖T (unitVec H)‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
variable [TopologicalSpace G]
theorem isUnitaryRep_comp [TopologicalSpace G'] (hρ : IsUnitaryRep ρ) {j : G' →* G} (hj : Continuous j) :
    IsUnitaryRep (ρ.comp j) := ⟨fun g => hρ.norm_apply (j g), fun v => (hρ.continuous_apply v).comp hj⟩
theorem IsIrrUnitary.comp [TopologicalSpace G'] (hπ : IsIrrUnitary π) {j : G' →* G} (hc : Continuous j)
    (hj : Function.Surjective j) : IsIrrUnitary (π.comp j) :=
  ⟨hπ.complete, isUnitaryRep_comp hπ.unitary hc, hπ.irred.1, fun W hW => hπ.irred.2 W ((isSubrep_comp hj).1 hW)⟩
theorem isIrrUnitary_charRep {χ : G →* Circle} (hχ : Continuous χ) : IsIrrUnitary (charRep χ) :=
  ⟨inferInstance, isUnitaryRep_charRep hχ, inferInstance, fun W _ => eq_bot_or_eq_top W⟩
variable [CompleteSpace K]
omit [TopologicalSpace G] in

theorem inner_eq_be_of_norm [CompleteSpace H] (h1 : ∀ g x, ‖π g x‖ = ‖x‖) (h2 : IsTopIrreducible π)
    (h3 : ∀ g x, ‖ρ g x‖ = ‖x‖) (hT : T ∈ homIn π ρ U) (hT' : T' ∈ homIn π ρ U') (x y : H) :
    ⟪T' y, T x⟫_ℂ = be T T' * ⟪y, x⟫_ℂ := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  have hπ : IsUnitaryRep π := ⟨h1, fun _ => continuous_of_discreteTopology⟩
  have hρ : IsUnitaryRep ρ := ⟨h3, fun _ => continuous_of_discreteTopology⟩
  obtain ⟨c, hc⟩ := GlobalTheory.hilbert_schur H G π h1 (fun S hS h => h2.2 S ⟨hS, h⟩) (T'.adjoint ∘L T) fun g => by
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    change ⟪y, π g (T'.adjoint (T x))⟫_ℂ = ⟪y, T'.adjoint (T (π g x))⟫_ℂ
    rw [← inv_inv g, ← hπ.inner_apply_left, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hT.2, hT'.2, hρ.inner_apply_left]
  have key : ∀ x y, ⟪T' y, T x⟫_ℂ = c * ⟪y, x⟫_ℂ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, show T'.adjoint (T x) = c • x from DFunLike.congr_fun hc x,
      inner_smul_right]
  have := h2.1
  rw [be_def, key, key, inner_self_eq_norm_sq_to_K, norm_unitVec]
  simp
theorem inner_eq_be (hπ : IsIrrUnitary π) (hρ : IsUnitaryRep ρ) (hT : T ∈ homIn π ρ U) (hT' : T' ∈ homIn π ρ U')
    (x y : H) : ⟪T' y, T x⟫_ℂ = be T T' * ⟪y, x⟫_ℂ :=
  have := hπ.complete
  inner_eq_be_of_norm hπ.unitary.norm_apply hπ.irred hρ.norm_apply hT hT' x y
theorem norm_apply_eq (hπ : IsIrrUnitary π) (hρ : IsUnitaryRep ρ) (hT : T ∈ homIn π ρ U) (x : H) :
    ‖T x‖ = ‖T (unitVec H)‖ * ‖x‖ := by
  have h := inner_eq_be hπ hρ hT hT x x
  rw [be_self, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    (Complex.ofReal_injective (by push_cast; exact h))
theorem isCopy_range (hπ : IsIrrUnitary π) (hρ : IsUnitaryRep ρ) (hT : T ∈ homIn π ρ U) (h0 : T ≠ 0) :
    IsCopy π ρ (LinearMap.range (T : H →ₗ[ℂ] K)) := by
  have := hπ.complete
  have hc : ‖T (unitVec H)‖ ≠ 0 := fun e => h0 (ContinuousLinearMap.ext fun x => norm_eq_zero.1 (by
    rw [norm_apply_eq hπ hρ hT, e, zero_mul]))
  refine isCopy_iff.2 ⟨⟨(‖T (unitVec H)‖ : ℂ)⁻¹ • (T : H →ₗ[ℂ] K), fun x => ?_⟩, fun g x => ?_,
    LinearMap.range_smul _ _ (inv_ne_zero (by exact_mod_cast hc))⟩
  · simp [norm_smul, norm_apply_eq hπ hρ hT x, hc]
  · simp [hT.2]
theorem multIn_ne_zero_iff (hπ : IsIrrUnitary π) (hρ : IsUnitaryRep ρ) : multIn π ρ U ≠ 0 ↔ ∃ W ≤ U, IsCopy π ρ W := by
  have := hπ.complete
  have := hπ.irred.1
  rw [Ne, multIn_eq_zero_iff, ← Ne, Submodule.ne_bot_iff]
  refine ⟨fun ⟨T, hT, h0⟩ => ⟨_, by rintro _ ⟨x, rfl⟩; exact hT.1 x, isCopy_range hπ hρ hT h0⟩, fun ⟨W, hW, h⟩ => ?_⟩
  obtain ⟨e, he, rfl⟩ := isCopy_iff.1 h
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact ⟨e.toContinuousLinearMap, ⟨fun x => hW ⟨x, rfl⟩, he⟩,
    fun h0 => hx (e.injective ((DFunLike.congr_fun h0 x).trans (map_zero e).symm))⟩
theorem uEquiv_of_multIn_ne_zero (hπ : IsIrrUnitary π) (hρ : IsIrrUnitary ρ) (h : multIn π ρ ⊤ ≠ 0) : UEquiv π ρ := by
  have := hπ.complete
  obtain ⟨W, -, hW⟩ := (multIn_ne_zero_iff hπ hρ.unitary).1 h
  have h1 := (hρ.irred.2 W hW.1).resolve_left (hW.isIrredSubrep hπ.irred).2.1
  obtain ⟨e, he, h2⟩ := isCopy_iff.1 hW
  exact ⟨.ofSurjective e (LinearMap.range_eq_top.1 (h2.trans h1)), he⟩
end Hom
section Dual
variable (G : Type) [Group G] [TopologicalSpace G]
structure IrrU : Type 1 where

  H : Type
  [nacg : NormedAddCommGroup H]
  [ips : InnerProductSpace ℂ H]

  π : G →* (H →L[ℂ] H)
  isIrr : IsIrrUnitary π
attribute [instance] IrrU.nacg IrrU.ips
variable {G}
instance (R : IrrU G) : CompleteSpace R.H := R.isIrr.complete
instance (R : IrrU G) : Nontrivial R.H := R.isIrr.irred.1
def IrrU.ofChar (χ : G →* Circle) (hχ : Continuous χ) : IrrU G := ⟨ℂ, charRep χ, isIrrUnitary_charRep hχ⟩
variable (G) in

instance IrrU.setoid : Setoid (IrrU G) where
  r R R' := UEquiv R.π R'.π
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩
variable (G) in

def UDual : Type 1 := Quotient (IrrU.setoid G)
def IrrU.cl (R : IrrU G) : UDual G := Quotient.mk _ R
def UDual.rep (c : UDual G) : IrrU G := Quotient.out c
theorem IrrU.cl_eq_iff {R R' : IrrU G} : R.cl = R'.cl ↔ UEquiv R.π R'.π := Quotient.eq
@[simp] theorem UDual.cl_rep (c : UDual G) : c.rep.cl = c := Quotient.out_eq c
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
def UDual.multIn (c : UDual G) (ρ : G →* (K →L[ℂ] K)) (U : Submodule ℂ K) : Cardinal := AutMult.multIn c.rep.π ρ U
theorem IrrU.cl_ofChar_inj {χ ψ : G →* Circle} (hχ : Continuous χ) (hψ : Continuous ψ) :
    (IrrU.ofChar χ hχ).cl = (IrrU.ofChar ψ hψ).cl ↔ χ = ψ := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  obtain ⟨e, he⟩ : UEquiv (charRep χ) (charRep ψ) := IrrU.cl_eq_iff.1 h
  ext g
  have h1 : e ((χ g : ℂ) • (1 : ℂ)) = (ψ g : ℂ) • e 1 := he g 1
  rw [map_smul] at h1
  exact smul_left_injective ℂ (e.map_ne_zero_iff.2 one_ne_zero) h1
end Dual
section Alg
variable {G G' V W X H : Type} [Group G] [Group G'] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev toRep (π : G →* (H →L[ℂ] H)) : Representation ℂ G H := (ContRepresentation.ofMonoidHom π).toRepresentation
def Contains (τ : Representation ℂ G V) (ρ : Representation ℂ G W) : Prop := ∃ f : τ.IntertwiningMap ρ, f ≠ 0
def isoPartAlg (σ : Representation ℂ G V) (ρ : Representation ℂ G W) : Submodule ℂ W :=
  ⨆ f : σ.IntertwiningMap ρ, LinearMap.range f.toLinearMap
def IsIsotypicAlg (σ : Representation ℂ G V) (ρ : Representation ℂ G W) : Prop := isoPartAlg σ ρ = ⊤
def IsIsotypicDense (σ : Representation ℂ G V) (π : G →* (H →L[ℂ] H)) : Prop :=
  (isoPartAlg σ (toRep π)).topologicalClosure = ⊤
variable {τ : Representation ℂ G X} {σ : Representation ℂ G V} {ρ : Representation ℂ G W}
end Alg
example : be (Complex.I • .id ℂ ℂ) (.id ℂ ℂ) = Complex.I ∧ be (.id ℂ ℂ) (Complex.I • .id ℂ ℂ) = -Complex.I := by
  have h : be (.id ℂ ℂ) (.id ℂ ℂ) = 1 := by rw [be_self, ContinuousLinearMap.id_apply, norm_unitVec]; simp
  constructor
  · rw [be, map_smul, LinearMap.smul_apply, ← be, h, smul_eq_mul, mul_one]
  · rw [be, map_smulₛₗ, ← be, h, smul_eq_mul, mul_one, Complex.conj_I]
example {G : Type} [Group G] [TopologicalSpace G] {χ ψ : G →* Circle} (hχ : Continuous χ) (hψ : Continuous ψ)
    (h : χ ≠ ψ) : multIn (charRep χ) (charRep ψ) ⊤ = 0 :=
  not_not.1 fun h0 => h ((IrrU.cl_ofChar_inj hχ hψ).1 (IrrU.cl_eq_iff.2
    (uEquiv_of_multIn_ne_zero (isIrrUnitary_charRep hχ) (isIrrUnitary_charRep hψ) h0)))
end GlobalTheory.AutMult
end


