-- Prove2me | Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T22:12:17.908426+00:00
-- url     : https://prove2.me/theorems/80969302-d9b5-539b-b7c7-114b58bf3e53
-- title:
--   Kappa Endpoints
-- statement:
--   Definitions and structural lemmas for Kappa Endpoints, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_16.hex_74.Thm_Formalism_FourierDecayAlt_P_S6x3_exists_theta
import Theorems.hex_1a.hex_bd.Thm_Formalism_FourierDecayAlt_P_S6x4_exists_theta
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_53.hex_b7.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_gramDetGen
import Theorems.hex_50.hex_4c.Thm_Formalism_HermitianLatticeCounting_Final_S6_finalSum
import Theorems.hex_90.hex_bd.Thm_Formalism_HermitianLatticeCounting_Final_S6_ratioBound
import Theorems.hex_a1.hex_32.Thm_Formalism_HermitianLatticeCounting_Final_S6_y1
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_64.hex_3a.Thm_Formalism_MainNotions_BridgeLemma_N_matrix
import Theorems.hex_ea.hex_67.Thm_Formalism_MainNotions_BridgeLemma_N_row
import Theorems.hex_3a.hex_b5.Thm_Formalism_MainNotions_BridgeLemma_f_mem_LamStd
import Theorems.hex_7b.hex_41.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_cast
import Theorems.hex_e2.hex_e3.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_last
import Theorems.hex_2e.hex_86.Thm_Formalism_MainNotions_BridgeLemma_gram_det_change
import Theorems.hex_1a.hex_09.Thm_Formalism_MainNotions_BridgeLemma_gram_det_eq
import Theorems.hex_3c.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_h_sub_left
import Theorems.hex_c0.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_h_sum_left
import Theorems.hex_f9.hex_5b.Thm_Formalism_MainNotions_BridgeLemma_h_sum_right
import Theorems.hex_72.hex_db.Thm_Formalism_MainNotions_BridgeLemma_mem_NSet_of_mem_N
import Theorems.hex_56.hex_f8.Thm_Formalism_MainNotions_BridgeLemma_not_BBne_of
import Theorems.hex_75.hex_86.Thm_Formalism_MainNotions_BridgeLemma_theta_eq_one
import Theorems.hex_7d.hex_55.Thm_Formalism_MainNotions_BridgeLemma_tie_Tu_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_4b.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_symm_zero
import Theorems.hex_38.hex_5c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_O_top
import Theorems.hex_c0.hex_46.Thm_Formalism_MainNotions_LocalModelPeriodLattices_R_top
import Theorems.hex_93.hex_8d.Thm_Formalism_MainNotions_LocalModelPeriodLattices_algebraMap_mem_O
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp
import Theorems.hex_7c.hex_c5.Thm_Formalism_MainNotions_LocalModelPeriodLattices_exists_theta
import Theorems.hex_5a.hex_8c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_measure_eq_relIndex_mul
import Theorems.hex_4e.hex_ea.Thm_Formalism_MainNotions_LocalModelPeriodLattices_mem_OF_of_mem_O
import Theorems.hex_64.hex_61.Thm_Formalism_MainNotions_LocalModelPeriodLattices_nontrivial_E
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
def nfH (S : HSpace E) : Formalism.HermitianLatticeCounting.S6.HermSpace E S.V where
  B := S.hT.flip
  herm x y := (a_herm y x).symm
  nondeg x h := S.nondeg.2 x h
def nfF (F : FlagG S r T) (hT : T ≠ 0) : Formalism.HermitianLatticeCounting.S6.FlagD (nfH S) r where
  e := F.fvec
  T := T
  indep := by
    have h : (fun a : Fin r => F.fvec a.castSucc) = F.e := funext (geo_fvec_cast F)
    rw [h]; exact F.e_indep
  iso a b := by rw [geo_fvec_cast, geo_fvec_cast]; exact F.e_iso b a
  zperp a := by rw [geo_fvec_cast, geo_fvec_last]; exact p_symm_zero S (F.z_orth a)
  zz := by rw [geo_fvec_last]; exact F.z_norm
  hT := hT
end Gen
section Rec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
theorem nf_T_ne (D : D7) (u : D.what₂.Word) : ((Tu D u : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (tie_Tu_pos D u).ne'
end Rec
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.HermitianLatticeCounting.S6
section Cov
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
end Cov
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
section Schur
variable {G : Type} [Group G] (Sg : Subgroup G)
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
end Schur
section Rec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
end Rec
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
section Rec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
end Rec
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
section HS
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end HS
section Rec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
def Ineq2a (D : D7) {u u' : D.what₂.Word} (Φ : Set (D.s.Term u u')) (c : ℝ) : Prop :=
  Summable (fun p : pairsIn D.s Φ => ‖D.s.pval p.1‖) →
    hsNormSq (KOf D.s u u' Φ) ≤ c * (∑' p : pairsIn D.s Φ, D.s.pval p.1).re
end Rec
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma
section Rec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
def ATie (X : TermTie D) : Prop := ∀ (u u' : D.what₂.Word) (t : D.s.Term u u'), X.Jt t = 0 → D.s.aTerm u u' t = 0
variable (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ)
end Rec
section Fam
variable {eps : ℝ} (Fm : FamP eps) (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
end Fam
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
section Rec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
def PFHost (D : D7) : Prop :=
  ∀ (l : ℕ) (x : D.host.E),
    ((Nloc (ddS D) D.R.rS l x : ℚ) : ℝ) = ∏ τ : D.what₂.Tau, absReal D.host.rdE (embS D τ) D.R.rS l x ^ 2
def AmplitudeBoundWithoutNorms (large₂ : SizeData₂ D) (om : ∀ u : D.what₂.Word, D.s.Term u u → ℝ) (CH Cs C : ℝ) : Prop :=
  ∀ u : D.what₂.Word, LatticeIndexAndWeightTheory.TieOK X u → ∀ t : D.s.Term u u, LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t →
    Real.sqrt (hsNormSq (X.Jt t)) ≤ Real.sqrt (Module.finrank ℂ (X.Hpi u) : ℝ) *
      (om u t * (C / D.R.k) ^ ((LatticeIndexAndWeightTheory.jOf X t : ℝ) * ((D.R.k : ℝ) - 1 - LatticeIndexAndWeightTheory.jOf X t) * D.R.f) *
        LatticeIndexAndWeightTheory.DelJ X t ^ (-(((D.R.k : ℝ) - 1 - LatticeIndexAndWeightTheory.jOf X t) / 2)) *
        Hb large₂.sc.b C D.R.m D.R.f ^ (C * (D.R.rS : ℝ) ^ 4) *
        ∏ τ, LatticeIndexAndWeightTheory.sg X t (large₂.sc.b ^ (CH * (D.R.m : ℝ))) τ ^ (-(Cs * D.R.k)))
end Rec
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped nonZeroDivisors NumberField
section Rec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
def pfEmb : D.what₂.Tau ⊕ D.what₂.Tau → (D.host.E →+* ℂ)
  | Sum.inl τ => embS D τ
  | Sum.inr τ => (starRingEnd ℂ).comp (embS D τ)
variable {D} (X : TermTie D)
end Rec
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def chk_SCone (D : D7) (large₂ : SizeData₂ D) (u : D.what₂.Word) (A : ℝ) : Prop :=
  ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u →
  ∀ Λ : LatV D, IsRowLat D F0 Λ →
    ∀ reps : Finset (Submodule (𝓞 D.host.E) (D.sp.X 0).V),
      Formalism.ThetaLiftIndependence.IsClassReps (D.sp.X 0).hT (L0X D Λ (lf D F0)) reps → ∀ de : ℕ, 1 ≤ de →
      (∑ L' ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℝ))⁻¹ *
          (cntPrim (D.sp.X 0).hT L' (D.R.k - 1) de : ℝ≥0∞)) ≤
        (∑ L' ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℝ))⁻¹) *
          ENNReal.ofReal (A ^ (1 * D.R.k * D.R.f) * Hb large₂.sc.b A D.R.m D.R.f ^ A *
            ((de : ℝ) / NT D u) ^ D.R.k * ((de : ℝ) * NT D u) ^ (A * (1 : ℕ) + A * Real.log D.R.f))
def chk_MassSum (D : D7) (u : D.what₂.Word) : Prop :=
  ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u →
  ∀ Λ : LatV D, IsRowLat D F0 Λ →
    ∀ reps : Finset (Submodule (𝓞 D.host.E) (D.sp.X 0).V),
      Formalism.ThetaLiftIndependence.IsClassReps (D.sp.X 0).hT (L0X D Λ (lf D F0)) reps →
      Formalism.HermitianLatticesTheory.mass (D.sp.X 0).hT (L0X D Λ (lf D F0)) =
        ∑ L' ∈ reps, ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℕ) : ℝ)⁻¹
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
open NumberField
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
end Gen
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
open NumberField
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
def t3Q (F : LFlag S r T) (F' : LFlag S r T') : Submodule E S.V := orth S (Xsp F ⊔ Xsp F')
def t3L (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') : Submodule (𝓞 E) S.V :=
  Lsub Λ F ⊓ toO S (t3Q F F')
def t3L' (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') : Submodule (𝓞 E) S.V :=
  Lsub Λ F' ⊓ toO S (t3Q F F')
def lamOneLattice (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') : Submodule (𝓞 E) S.V :=
  (Λ ⊓ toO S (t3Q F F')) ⊔ toO S (Isp F.fl F'.fl)
variable (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (F : LFlag S r T) (F' : LFlag S r T')
  (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z)
include hΛ hz hz'
end Gen
section Emb
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
def t3BN (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') : Submodule (𝓞 E) S.V :=
  Λ ⊓ toO S (Xsp F ⊔ Xsp F')
def t3BD (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') : Submodule (𝓞 E) S.V :=
  XLam Λ F ⊔ XLam Λ F'
end Emb
section Fin
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
end Fin
section Rec
variable {D : D7} (X : TermTie D)
def DiscriminantBound {u : D.what₂.Word} (t : D.s.Term u u) : Prop :=
  (idx (hS D) (t3L (X.abelian₂ t) (X.fl t) (X.fl' t)) (lamOneLattice (X.abelian₂ t) (X.fl t) (X.fl' t)) : ℝ) *
      (idx (hS D) (t3BN (X.abelian₂ t) (X.fl t) (X.fl' t)) (t3BD (X.abelian₂ t) (X.fl t) (X.fl' t)) : ℝ) ≤
    LatticeIndexAndWeightTheory.DelJ X t / (LatticeIndexAndWeightTheory.b1T X t : ℝ) ^ 2
end Rec
section Halves
variable {D : D7} (X : TermTie D)
def pairingDiscriminantIndex {u : D.what₂.Word} (t : D.s.Term u u) : ℕ :=
  idx (hS D) (Formalism.HermitianLatticesTheory.dual (hS D).hT (XLam (X.abelian₂ t) (X.fl t)) ⊓ toO (hS D) (Xsp (X.fl' t)))
    (XLam (X.abelian₂ t) (X.fl' t) ⊔ toO (hS D) (LatticeIndexAndWeightTheory.Iof X t))
def DiscriminantIndexHalf {u : D.what₂.Word} (t : D.s.Term u u) : Prop :=
  idx (hS D) (t3L (X.abelian₂ t) (X.fl t) (X.fl' t)) (lamOneLattice (X.abelian₂ t) (X.fl t) (X.fl' t)) *
      idx (hS D) (t3BN (X.abelian₂ t) (X.fl t) (X.fl' t)) (t3BD (X.abelian₂ t) (X.fl t) (X.fl' t)) ≤ pairingDiscriminantIndex X t
def DiscriminantIndexSecondHalf {u : D.what₂.Word} (t : D.s.Term u u) : Prop :=
  (pairingDiscriminantIndex X t : ℝ) ≤ LatticeIndexAndWeightTheory.DelJ X t / (LatticeIndexAndWeightTheory.b1T X t : ℝ) ^ 2
end Halves
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
open NumberField
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Det
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
end Det
section RecDet
variable {D : D7} (X : TermTie D)
def b1T' {u : D.what₂.Word} (t : D.s.Term u u) : ℕ :=
  idx (hS D) (XLam (X.abelian₂ t) (X.fl' t))
    ((X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl' t) (LatticeIndexAndWeightTheory.jOf X t))) ⊔ (X.abelian₂ t ⊓ toO (hS D) (LatticeIndexAndWeightTheory.Iof X t)))
def FrameDeterminantBound {u : D.what₂.Word} (t : D.s.Term u u) : Prop :=
  latDet (hS D) ((X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl t) (LatticeIndexAndWeightTheory.jOf X t))) ⊔
    (X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl' t) (LatticeIndexAndWeightTheory.jOf X t)))) ≤ LatticeIndexAndWeightTheory.DelJ X t
def BOneComparison {u : D.what₂.Word} (t : D.s.Term u u) : Prop := LatticeIndexAndWeightTheory.b1T X t ≤ b1T' X t
end RecDet
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Same
variable (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ)
end Same
section Sizes
variable (D : D7) (large₂ : SizeData₂ D)
end Sizes
section Close
def k2C0 (C : ℝ) : ℝ := if h : 1 ≤ C then (Formalism.HermitianLatticeCounting.Final.S6.finalSum C h).choose else 0
def k2A (D : D7) (large₂ : SizeData₂ D) (C : ℝ) (j : ℕ) : ℝ :=
  Real.exp (C * (D.R.m : ℝ) ^ 6 * D.R.f * large₂.sc.L) * (C / D.R.k) ^ (j * (D.R.k - 1 - j) * D.R.f)
def k2B (D : D7) (large₂ : SizeData₂ D) (C : ℝ) : ℝ := (∑ j ∈ Finset.Icc 1 D.R.rS, k2A D large₂ C j) ^ 2
end Close
section Main
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D)
def RowPairWeightBound (u : D.what₂.Word) (Q : D.s.Pair u u → Prop) (M B : ℝ) : Prop :=
  ∀ S : Finset (D.s.Pair u u), (∀ p ∈ S, Q p) → ∑ p ∈ S, wP X p ≤ M * dimPi (hc := D.hcW) u * B
def k2Q (D : D7) (u : D.what₂.Word) (Φ : Set (D.s.Term u u)) (p : D.s.Pair u u) : Prop := p ∈ pairsIn D.s Φ
def PairBoundOnFamily (D : D7) (u : D.what₂.Word) (Φ : Set (D.s.Term u u)) : Prop :=
  Summable (fun p : pairsIn D.s Φ => ‖D.s.pval p.1‖) ∧
    (∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ))) ^ D.R.f * gaG D * (∑' p : pairsIn D.s Φ, D.s.pval p.1).re ≤
      (D.duS u : ℝ) * Real.exp (-((D.R.k : ℝ) * D.R.f * Real.log D.R.k))
def k2G0 (D : D7) (u : D.what₂.Word) : Set (D.s.Term u u) := {t | LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t}
def IrrelevantAmplitudeZero (u : D.what₂.Word) : Prop :=
  ∀ t : D.s.Term u u, D.s.Gterm t = 0 → ¬ D.s.relevant t → X.Jt t = 0
def k2QJ (u : D.what₂.Word) (j' j'' : ℕ) (p : D.s.Pair u u) : Prop :=
  LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement (D.s.pfst p) ∧ LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement (D.s.psnd p) ∧ LatticeIndexAndWeightTheory.jOf X (D.s.pfst p) = j' ∧ LatticeIndexAndWeightTheory.jOf X (D.s.psnd p) = j''
end Main
section Abstract
def k2R0 (N : ℕ) : ℕ := if h : 1 ≤ N then (Formalism.HermitianLatticeCounting.Final.S6.ratioBound N h).choose else 0
end Abstract
section Labels
variable {D : D7} (X : TermTie D) {u : D.what₂.Word}
def k2lab (t : D.s.Term u u) : ℕ → D.host.E :=
  fun l => if l ≤ LatticeIndexAndWeightTheory.jOf X t then Dl (X.fl t).fl (X.fl' t).fl l else 0
def k2ends (D : D7) (j : ℕ) (δ : ℕ → D.host.E) : Finset ℕ := by
  classical exact (Finset.Icc 1 j).filter (fun l => δ l ≠ 0)
def k2Del (D : D7) (j : ℕ) (δ : ℕ → D.host.E) : ℝ := (Nloc (ddS D) D.R.rS j (δ j) : ℝ)
def k2sg (D : D7) (H1 : ℝ) (j : ℕ) (δ : ℕ → D.host.E) (τ : D.what₂.Tau) : ℝ :=
  (k2ends D j δ).fold max 1 (fun l => absReal D.host.rdE (embS D τ) D.R.rS l (δ l) / (2 * H1) ^ (2 * D.R.rS))
def k2S (D : D7) (H1 : ℝ) (j : ℕ) (δ : ℕ → D.host.E) : ℝ := ∏ τ, k2sg D H1 j δ τ
end Labels
section Steps
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
def k2a (CH Cs C : ℝ) (j : ℕ) (δ : ℕ → D.host.E) : ℝ :=
  (C / D.R.k) ^ ((j : ℝ) * ((D.R.k : ℝ) - 1 - j) * D.R.f) * k2Del D j δ ^ (-(((D.R.k : ℝ) - 1 - j) / 2)) *
    Hb large₂.sc.b C D.R.m D.R.f ^ (C * (D.R.rS : ℝ) ^ 4) * k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j δ ^ (-(Cs * D.R.k))
def k2e (CH Ch Cp : ℝ) (j : ℕ) (δ : ℕ → D.host.E) : ℝ :=
  k2Del D j δ ^ ((D.R.k : ℝ) / 2) * Hb large₂.sc.b Ch D.R.m D.R.f ^ (Ch * (D.R.rS : ℝ) ^ 4) *
    k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j δ ^ (Cp * D.R.k)
def LabelledPairBound (om : ∀ u : D.what₂.Word, D.s.Term u u → ℝ) (u : D.what₂.Word) (M CH Ch Cp : ℝ) : Prop :=
  ∀ j' ∈ Finset.Icc 1 D.R.rS, ∀ j'' ∈ Finset.Icc 1 D.R.rS, ∀ (δ' δ'' : ℕ → D.host.E) (S : Finset (D.s.Pair u u)),
    (∀ p ∈ S, k2QJ X u j' j'' p ∧ k2lab X (D.s.pfst p) = δ' ∧ k2lab X (D.s.psnd p) = δ'') →
    ∑ p ∈ S, X.wRow p * (om u (D.s.pfst p) * om u (D.s.psnd p)) ≤ M * (k2e large₂ CH Ch Cp j' δ' * k2e large₂ CH Ch Cp j'' δ'')
def MinorCosetSum (u : D.what₂.Word) (CH Cc : ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 1 D.R.rS, ∀ T : Finset (ℕ → D.host.E),
    (∀ δ ∈ T, ∃ t : D.s.Term u u, LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t ∧ LatticeIndexAndWeightTheory.jOf X t = j ∧ k2lab X t = δ) →
    ∑ δ ∈ T, k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j δ ^ (-(3 * (D.R.rS : ℝ))) ≤
      Hb large₂.sc.b Cc D.R.m D.R.f ^ (Cc * (D.R.rS : ℝ))
def k2A1 (C Ch Cc : ℝ) (j : ℕ) : ℝ :=
  (C / D.R.k) ^ ((j : ℝ) * ((D.R.k : ℝ) - 1 - j) * D.R.f) * Hb large₂.sc.b C D.R.m D.R.f ^ (C * (D.R.rS : ℝ) ^ 4) *
    Hb large₂.sc.b Ch D.R.m D.R.f ^ (Ch * (D.R.rS : ℝ) ^ 4) * Hb large₂.sc.b C D.R.m D.R.f ^ (((j : ℝ) + 1) / 2) *
    Hb large₂.sc.b Cc D.R.m D.R.f ^ (Cc * (D.R.rS : ℝ))
def AmplitudeNormBound (om : ∀ u : D.what₂.Word, D.s.Term u u → ℝ) (u : D.what₂.Word) (CH Cs C : ℝ) : Prop :=
  ∀ t : D.s.Term u u, LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t →
    aT X t ≤ Real.sqrt (dimPi (hc := D.hcW) u) * (om u t * k2a large₂ CH Cs C (LatticeIndexAndWeightTheory.jOf X t) (k2lab X t))
end Steps
section Assembly
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
def k2Cf (C Ch Cc : ℝ) : ℝ := 1 + C + C ^ 2 + Ch ^ 2 + Cc ^ 2
end Assembly
section Final
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
def LineInequalityFamily (D : D7) (u : D.what₂.Word) : Prop :=
  Summable (fun p : pairsIn D.s (k2G0 D u) => ‖D.s.pval p.1‖) →
    hsNormSq (KOf D.s u u (k2G0 D u)) ≤
      (∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ))) ^ D.R.f * gaG D * (∑' p : pairsIn D.s (k2G0 D u), D.s.pval p.1).re
def SingleTermRemainder (C' Cl Cg cb Cu cT CT C0 CH Cs ComplexParameterFamilyContinuity C4 Ch Cp Cc : ℝ) : Prop :=
  (∀ u, MinorCosetSum large₂ X u CH Cc) ∧
  ∀ u : D.what₂.Word, ∃ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (what₂ : Finset (LatV D)),
    F0.e = D.sp.hypE ∧ F0.z = D.zmOf u ∧ IsRowReps D F0 what₂ ∧
    ∀ om : ∀ u : D.what₂.Word, D.s.Term u u → ℝ, (∀ u t, 0 < om u t) → LatticeIndexAndWeightTheory.TieOK X u → LatticeIndexAndWeightTheory.T2 D large₂ X om CH Cs ComplexParameterFamilyContinuity →
      LatticeIndexAndWeightTheory.LatticeIndicesFiniteBound D X → LatticeIndexAndWeightTheory.TermWeightSumAboveBound D large₂ X om ComplexParameterFamilyContinuity →
      LatticeIndexAndWeightTheory.Conclusion4 D large₂ C' Cl Cg cb Cu cT CT C0 C4 → LatticeIndexAndWeightTheory.adm5 → LabelledPairBound large₂ X om u (massRows D F0 what₂) CH Ch Cp
end Final
section PairsS
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
def k2s {u : D.what₂.Word} (p : D.s.Pair u u) : ℕ :=
  min D.R.k (Module.finrank D.host.E (Hp (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p))) -
    Module.finrank D.host.E
      (Lat.Th (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) (X.fl' (D.s.psnd p)) (X.beta p)))
def k2Fm (u : D.what₂.Word) (Cn : ℕ) (Dp Dpp : ℝ) (s : ℕ) : ℝ :=
  ((Cn : ℝ) / (gS D : ℝ)) ^ (s * D.R.k * D.R.f) * (Dp * Dpp * NT D u) ^ (Cn * s) * ((Cn * s * D.R.f : ℕ) : ℝ) ^ (4 * s * D.R.f)
def k2Fk (u : D.what₂.Word) (Hh SS : ℝ) : ℝ :=
  (2 / (gS D : ℝ)) ^ (D.R.k * D.R.k * D.R.f) * ((4 * D.R.k * D.R.f : ℕ) : ℝ) ^ (4 * D.R.k * D.R.f) * NT D u ^ D.R.k *
    (Hh ^ (10 * D.R.k) * SS ^ (10 * D.R.k))
def k2F (u : D.what₂.Word) (Cn : ℕ) (Dp Dpp Hh SS : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 1 else if s < D.R.k then k2Fm u Cn Dp Dpp s else if s = D.R.k then k2Fk u Hh SS else 0
def PairsOfCorank (om : ∀ u : D.what₂.Word, D.s.Term u u → ℝ) (u : D.what₂.Word) (M CH Ch Cp C : ℝ) (Cn : ℕ) : Prop :=
  ∀ j' ∈ Finset.Icc 1 D.R.rS, ∀ j'' ∈ Finset.Icc 1 D.R.rS, ∀ (δ' δ'' : ℕ → D.host.E) (s : ℕ) (S : Finset (D.s.Pair u u)),
    (∀ p ∈ S, k2QJ X u j' j'' p ∧ k2lab X (D.s.pfst p) = δ' ∧ k2lab X (D.s.psnd p) = δ'' ∧ k2s X p = s) →
    ∑ p ∈ S, X.wRow p * (om u (D.s.pfst p) * om u (D.s.psnd p)) ≤
      M * (k2e large₂ CH Ch Cp j' δ' * k2e large₂ CH Ch Cp j'' δ'') *
        k2F u Cn (k2Del D j' δ') (k2Del D j'' δ'') (Hb large₂.sc.b C D.R.m D.R.f)
          (k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j' δ' * k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j'' δ'') s
def CorankRemainder (C' Cl Cg cb Cu cT CT C0 CH Cs ComplexParameterFamilyContinuity C4 Ch Cp Cc : ℝ) (Cn : ℕ) : Prop :=
  (∀ u, MinorCosetSum large₂ X u CH Cc) ∧
  ∀ u : D.what₂.Word, ∃ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (what₂ : Finset (LatV D)),
    F0.e = D.sp.hypE ∧ F0.z = D.zmOf u ∧ IsRowReps D F0 what₂ ∧
    ∀ om : ∀ u : D.what₂.Word, D.s.Term u u → ℝ, (∀ u t, 0 < om u t) → LatticeIndexAndWeightTheory.TieOK X u → LatticeIndexAndWeightTheory.T2 D large₂ X om CH Cs ComplexParameterFamilyContinuity →
      LatticeIndexAndWeightTheory.LatticeIndicesFiniteBound D X → LatticeIndexAndWeightTheory.TermWeightSumAboveBound D large₂ X om ComplexParameterFamilyContinuity →
      LatticeIndexAndWeightTheory.Conclusion4 D large₂ C' Cl Cg cb Cu cT CT C0 C4 → LatticeIndexAndWeightTheory.adm5 → PairsOfCorank large₂ X om u (massRows D F0 what₂) CH Ch Cp ComplexParameterFamilyContinuity Cn
end PairsS
section Fam
variable {eps : ℝ} (Fm : FamP eps) (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
end Fam
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
section NGa
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
open MeasureTheory in

theorem ng_scale (hOK : M.OK) (x : Eˣ) :
    ∃ c : NNReal, ∀ s : Set E, IsOpen s → M.mu ((fun y => (x : E) * y) '' s) = c * M.mu s := by
  have := hOK.loc
  have := hOK.char0
  have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK M hOK
  have := hOK.borel
  have := hOK.haar.haar
  obtain ⟨hO, hC, -⟩ := Formalism.MainNotions.LocalModelPeriodLattices.O_top M.L
  have hlc : LocallyCompactSpace E :=
    hC.locallyCompactSpace_of_mem_nhds_of_addGroup (hO.mem_nhds M.L.O.zero_mem)
  let e : E ≃+ E := AddAut.mulLeft (x⁻¹)
  have he : ∀ y, e y = ((x⁻¹ : Eˣ) : E) * y := fun y => rfl
  have hes : ∀ y, e.symm y = (x : E) * y := by
    intro y
    apply e.injective
    rw [AddEquiv.apply_symm_apply, he, ← mul_assoc, Units.inv_mul, one_mul]
  have hc1 : Continuous e := by
    have : (e : E → E) = fun y => ((x⁻¹ : Eˣ) : E) * y := funext he
    rw [this]; fun_prop
  have hc2 : Continuous e.symm := by
    have : (e.symm : E → E) = fun y => (x : E) * y := funext hes
    rw [this]; fun_prop
  have hH : (Measure.map e M.mu).IsAddHaarMeasure := e.isAddHaarMeasure_map M.mu hc1 hc2
  refine ⟨(Measure.map e M.mu).addHaarScalarFactor M.mu, fun s hs => ?_⟩
  have h1 := Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen (Measure.map e M.mu) M.mu hs
  rw [Measure.map_apply hc1.measurable hs.measurableSet] at h1
  have h2 : e ⁻¹' s = (fun y => (x : E) * y) '' s := by
    ext y
    constructor
    · intro hy
      exact ⟨e y, hy, by show (x : E) * e y = y; rw [he, ← mul_assoc, Units.mul_inv, one_mul]⟩
    · rintro ⟨z, hz, rfl⟩
      show e ((x : E) * z) ∈ s
      rw [he, ← mul_assoc, Units.inv_mul, one_mul]; exact hz
  rw [h2] at h1
  rw [h1]; rfl
theorem ng_modK (hOK : M.OK) {x : E} (hx : IsUnit x) : 0 < M.modK x ∧ (x ∈ M.L.O → M.modK x ≤ 1) := by
  have := hOK.loc
  have := hOK.char0
  have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK M hOK
  have := hOK.borel
  have := hOK.haar.haar
  obtain ⟨hO, hC, -⟩ := Formalism.MainNotions.LocalModelPeriodLattices.O_top M.L
  obtain ⟨hRo, hRc, -⟩ := Formalism.MainNotions.LocalModelPeriodLattices.R_top M hOK
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨c, hc⟩ := ng_scale hOK u
  have hm : M.modK (u : E) = c := by
    unfold Model.modK
    rw [hc _ hRo, hOK.haar.volR, mul_one]; rfl
  have hOpos : 0 < M.mu (M.L.O : Set E) := hO.measure_pos M.mu ⟨0, M.L.O.zero_mem⟩
  have hOfin : M.mu (M.L.O : Set E) < ⊤ := hC.measure_lt_top
  constructor
  · rw [hm]
    have h1 : IsOpen ((fun y => (u : E) * y) '' (M.L.O : Set E)) := by
      have : (fun y => (u : E) * y) '' (M.L.O : Set E) = (fun y => ((u⁻¹ : Eˣ) : E) * y) ⁻¹' (M.L.O : Set E) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          show ((u⁻¹ : Eˣ) : E) * ((u : E) * z) ∈ M.L.O
          rw [← mul_assoc, Units.inv_mul, one_mul]; exact hz
        · intro hy
          exact ⟨_, hy, by show (u : E) * (((u⁻¹ : Eˣ) : E) * y) = y; rw [← mul_assoc, Units.mul_inv, one_mul]⟩
      rw [this]
      exact hO.preimage (by fun_prop)
    have h2 : 0 < M.mu ((fun y => (u : E) * y) '' (M.L.O : Set E)) :=
      h1.measure_pos M.mu ⟨(u : E) * 0, 0, M.L.O.zero_mem, rfl⟩
    rw [hc _ hO] at h2
    have h3 : (c : ENNReal) ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact lt_irrefl _ h2
    have h4 : c ≠ 0 := fun h => h3 (by rw [h]; rfl)
    exact_mod_cast pos_iff_ne_zero.2 h4
  · intro hx
    rw [hm]
    have h1 : (fun y => (u : E) * y) '' (M.L.O : Set E) ⊆ (M.L.O : Set E) := by
      rintro _ ⟨z, hz, rfl⟩
      exact M.L.O.mul_mem hx hz
    have h2 := MeasureTheory.measure_mono (μ := M.mu) h1
    rw [hc _ hO] at h2
    by_contra hlt
    push Not at hlt
    have h3 : (1 : ENNReal) < c := by exact_mod_cast hlt
    have h4 : M.mu (M.L.O : Set E) < c * M.mu (M.L.O : Set E) := by
      calc M.mu (M.L.O : Set E) = 1 * M.mu (M.L.O : Set E) := (one_mul _).symm
        _ < c * M.mu (M.L.O : Set E) := ENNReal.mul_lt_mul_left hOpos.ne' hOfin.ne h3
    exact absurd h2 (not_le.2 h4)
theorem norm_basic_character_eq_one (hOK : M.OK) (x : E) : ‖M.L.psi0 x‖ = 1 := by
  have := hOK.loc
  have := hOK.char0
  have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK M hOK
  obtain ⟨-, hC, hU⟩ := Formalism.MainNotions.LocalModelPeriodLattices.O_top M.L
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hπ0 : (π : F) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)

  have key : ∀ y : E, ‖M.L.psi0 y‖ ≤ 1 := by
    intro y
    obtain ⟨m, hm⟩ := hU π hπ y
    have hm := hm m le_rfl
    set u : E := algebraMap F E ((π : F)⁻¹) ^ m with hu
    have huπ : u * algebraMap F E π ^ m = 1 := by
      rw [hu, ← mul_pow, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_pow]
    have hK : IsCompact ((fun z => u * z) '' (M.L.O : Set E)) := hC.image (by fun_prop)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun z => M.L.psi0 z) M.L.local_additive_char_continuous.continuousOn
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hlt
    have hmem : (n : ℕ) • y ∈ (fun z => u * z) '' (M.L.O : Set E) := by
      refine ⟨n • (algebraMap F E π ^ m * y), M.L.O.nsmul_mem hm n, ?_⟩
      show u * (n • (algebraMap F E π ^ m * y)) = n • y
      rw [mul_smul_comm, ← mul_assoc, huπ, one_mul]
    have h1 := hB _ hmem
    rw [AddChar.map_nsmul_eq_pow, norm_pow] at h1
    exact absurd h1 (not_le.2 hn)
  have h1 := key x
  have h2 := key (-x)
  have h3 : M.L.psi0 x * M.L.psi0 (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h4 : ‖M.L.psi0 x‖ * ‖M.L.psi0 (-x)‖ = 1 := by rw [← norm_mul, h3, norm_one]
  have h5 : 0 ≤ ‖M.L.psi0 x‖ := norm_nonneg _
  nlinarith
theorem two_le_residue_card (hOK : M.OK) : 2 ≤ qF F := by
  have := hOK.loc
  unfold qF
  have : Finite 𝓀[F] := inferInstance
  exact Finite.one_lt_card
open MeasureTheory in
theorem ng_modK_nonunit (hOK : M.OK) (a : 𝒪[F]) (ha0 : (a : F) ≠ 0) (hau : ¬ IsUnit a) :
    M.modK (algebraMap F E a) ≤ (((qF F : ℝ)) ^ 2)⁻¹ := by
  have := hOK.loc
  have := hOK.char0
  have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK M hOK
  have := hOK.borel
  have := hOK.haar.haar
  have hnt := Formalism.MainNotions.LocalModelPeriodLattices.nontrivial_E M.L
  obtain ⟨hO, hC, -⟩ := Formalism.MainNotions.LocalModelPeriodLattices.O_top M.L
  obtain ⟨hRo, hRc, -⟩ := Formalism.MainNotions.LocalModelPeriodLattices.R_top M hOK
  have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  obtain ⟨θ, hθO, hθc, D, hD0, hD⟩ := Formalism.MainNotions.LocalModelPeriodLattices.exists_theta M.L
  have hua : IsUnit (algebraMap F E (a : F)) := ha0.isUnit.map _
  obtain ⟨u, hu⟩ := hua
  obtain ⟨c, hc⟩ := ng_scale hOK u
  have hm : M.modK (algebraMap F E (a : F)) = c := by
    unfold Model.modK
    rw [← hu, hc _ hRo, hOK.haar.volR, mul_one]; rfl

  let OO : AddSubgroup E := M.L.O.toAddSubgroup
  let am : E →+ E := AddMonoidHom.mulLeft (algebraMap F E (a : F))
  have ham : Function.Injective am := by
    intro x y hxy
    have h1 : (u : E) * x = (u : E) * y := by rw [hu]; exact hxy
    exact u.isUnit.mul_left_cancel h1
  let ψ : 𝒪[F] × 𝒪[F] →+ E :=
    { toFun := fun p => algebraMap F E (p.1 : F) + algebraMap F E (p.2 : F) * θ
      map_zero' := by simp
      map_add' := by
        intro p p'
        simp only [Prod.fst_add, Prod.snd_add, Subring.coe_add, map_add]
        ring }
  have hψ : ∀ p, ψ p = algebraMap F E (p.1 : F) + algebraMap F E (p.2 : F) * θ := fun _ => rfl
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h0
    rw [hψ] at h0
    simp only at h0
    have h1 : algebraMap F E (x : F) - algebraMap F E (y : F) * θ = 0 := by
      have := congrArg M.L.cj h0
      rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hθc, map_zero] at this
      rw [← this]; ring
    have h2 : algebraMap F E (2 * (x : F)) = 0 := by
      rw [map_mul, map_ofNat]
      linear_combination h0 + h1
    have hx : (x : F) = 0 := by
      have := hinj (h2.trans (map_zero _).symm)
      simpa using this
    have h3 : algebraMap F E ((y : F) * (D : F)) = 0 := by
      rw [map_mul, ← hD]
      have h4 : algebraMap F E (y : F) * θ = 0 := by rw [hx, map_zero, zero_add] at h0; exact h0
      rw [← mul_assoc, h4, zero_mul]
    have hy : (y : F) = 0 := by
      have := hinj (h3.trans (map_zero _).symm)
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hD0
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  let A' : AddSubgroup E := (⊤ : AddSubgroup (𝒪[F] × 𝒪[F])).map ψ
  let J : AddSubgroup 𝒪[F] := (Ideal.span {a}).toAddSubgroup
  have hA'O : A' ≤ OO := by
    rintro _ ⟨p, -, rfl⟩
    exact M.L.O.add_mem (Formalism.MainNotions.LocalModelPeriodLattices.algebraMap_mem_O M.L p.1)
      (M.L.O.mul_mem (Formalism.MainNotions.LocalModelPeriodLattices.algebraMap_mem_O M.L p.2) hθO)

  have h2D : (2 * (D : F)) ≠ 0 := mul_ne_zero two_ne_zero hD0
  obtain ⟨w, hw⟩ := (h2D.isUnit.map (algebraMap F E))
  have hsub : (fun y => (w : E) * y) '' (M.L.O : Set E) ⊆ (A' : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, c', ht, hc', he⟩ := Formalism.MainNotions.LocalModelPeriodLattices.decomp M.L θ hθc D hD x
    have htO : t ∈ 𝒪[F] := Formalism.MainNotions.LocalModelPeriodLattices.mem_OF_of_mem_O M.L t (by
      rw [ht]; exact M.L.O.add_mem hx (Formalism.MainNotions.LocalModelPeriodLattices.cj_mem_O M.L _ hx))
    have hcO : c' ∈ 𝒪[F] := Formalism.MainNotions.LocalModelPeriodLattices.mem_OF_of_mem_O M.L c' (by
      rw [hc']; exact M.L.O.mul_mem (M.L.O.sub_mem hx (Formalism.MainNotions.LocalModelPeriodLattices.cj_mem_O M.L _ hx)) hθO)
    refine ⟨(D * ⟨t, htO⟩, ⟨c', hcO⟩), trivial, ?_⟩
    show algebraMap F E ((D : F) * t) + algebraMap F E c' * θ = (w : E) * x
    rw [hw, he]
  have hwo : IsOpen ((fun y => (w : E) * y) '' (M.L.O : Set E)) := by
    have : (fun y => (w : E) * y) '' (M.L.O : Set E) = (fun y => ((w⁻¹ : Eˣ) : E) * y) ⁻¹' (M.L.O : Set E) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        show ((w⁻¹ : Eˣ) : E) * ((w : E) * z) ∈ M.L.O
        rw [← mul_assoc, Units.inv_mul, one_mul]; exact hz
      · intro hy
        exact ⟨_, hy, by show (w : E) * (((w⁻¹ : Eˣ) : E) * y) = y; rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    rw [this]
    exact hO.preimage (by fun_prop)
  have hA'o : IsOpen (A' : Set E) :=
    AddSubgroup.isOpen_of_mem_nhds A' (Filter.mem_of_superset (hwo.mem_nhds ⟨0, M.L.O.zero_mem, mul_zero _⟩) hsub)
  have hOOc : IsCompact (OO : Set E) := hC
  have hidx1 := (Formalism.MainNotions.LocalModelPeriodLattices.measure_eq_relIndex_mul M.mu A' OO hA'O hA'o hOOc).1

  have haO : OO.map am ≤ OO := by
    rintro _ ⟨x, hx, rfl⟩
    exact M.L.O.mul_mem (Formalism.MainNotions.LocalModelPeriodLattices.algebraMap_mem_O M.L a) hx
  have hset : ((OO.map am : AddSubgroup E) : Set E) = (fun y => (u : E) * y) '' (M.L.O : Set E) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hu]; rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hu]; rfl⟩
  have haOo : IsOpen ((OO.map am : AddSubgroup E) : Set E) := by
    rw [hset]
    have : (fun y => (u : E) * y) '' (M.L.O : Set E) = (fun y => ((u⁻¹ : Eˣ) : E) * y) ⁻¹' (M.L.O : Set E) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        show ((u⁻¹ : Eˣ) : E) * ((u : E) * z) ∈ M.L.O
        rw [← mul_assoc, Units.inv_mul, one_mul]; exact hz
      · intro hy
        exact ⟨_, hy, by show (u : E) * (((u⁻¹ : Eˣ) : E) * y) = y; rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    rw [this]
    exact hO.preimage (by fun_prop)
  obtain ⟨hN0, hN⟩ := Formalism.MainNotions.LocalModelPeriodLattices.measure_eq_relIndex_mul M.mu (OO.map am) OO haO haOo hOOc

  have hmap : A'.map am = (J.prod J).map ψ := by
    ext z
    constructor
    · rintro ⟨_, ⟨p, -, rfl⟩, rfl⟩
      refine ⟨(a * p.1, a * p.2), ⟨Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a),
        Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)⟩, ?_⟩
      show algebraMap F E ((a : F) * (p.1 : F)) + algebraMap F E ((a : F) * (p.2 : F)) * θ =
        algebraMap F E (a : F) * (algebraMap F E (p.1 : F) + algebraMap F E (p.2 : F) * θ)
      rw [map_mul, map_mul]; ring
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      obtain ⟨x1, hx1⟩ := Ideal.mem_span_singleton'.1 hx
      obtain ⟨y1, hy1⟩ := Ideal.mem_span_singleton'.1 hy
      refine ⟨ψ (x1, y1), ⟨(x1, y1), trivial, rfl⟩, ?_⟩
      show algebraMap F E (a : F) * (algebraMap F E (x1 : F) + algebraMap F E (y1 : F) * θ) =
        algebraMap F E (x : F) + algebraMap F E (y : F) * θ
      have hx2 : (x : F) = (x1 : F) * (a : F) := by rw [← Subring.coe_mul]; exact congrArg Subtype.val hx1.symm
      have hy2 : (y : F) = (y1 : F) * (a : F) := by rw [← Subring.coe_mul]; exact congrArg Subtype.val hy1.symm
      rw [hx2, hy2, map_mul, map_mul]
      ring
  have e1 : (A'.map am).relIndex (OO.map am) = A'.relIndex OO :=
    AddSubgroup.relIndex_map_map_of_injective A' OO ham
  have e2 : (A'.map am).relIndex A' = J.index * J.index := by
    rw [hmap, AddSubgroup.relIndex_map_map_of_injective (J.prod J) ⊤ hψinj, AddSubgroup.relIndex_top_right,
      AddSubgroup.index_prod]
  have hle1 : A'.map am ≤ OO.map am := AddSubgroup.map_mono hA'O
  have hle2 : A'.map am ≤ A' := by
    rw [hmap]; exact AddSubgroup.map_mono le_top
  have e3 := AddSubgroup.relIndex_mul_relIndex (A'.map am) (OO.map am) OO hle1 haO
  have e4 := AddSubgroup.relIndex_mul_relIndex (A'.map am) A' OO hle2 hA'O
  have e5 : (OO.map am).relIndex OO = J.index * J.index := by
    rw [e1] at e3
    rw [e2] at e4
    have : A'.relIndex OO * (OO.map am).relIndex OO = A'.relIndex OO * (J.index * J.index) := by
      rw [e3, ← e4, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hidx1) this
  have hJ0 : J.index ≠ 0 := fun h => hN0 (by rw [e5, h, zero_mul])
  have hJm : J ≤ (IsLocalRing.maximalIdeal 𝒪[F]).toAddSubgroup := by
    intro x hx
    have h1 : Ideal.span {a} ≤ IsLocalRing.maximalIdeal 𝒪[F] := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact (IsLocalRing.mem_maximalIdeal a).2 hau
    exact h1 hx
  have hq : qF F ≤ J.index := by
    have h1 : (IsLocalRing.maximalIdeal 𝒪[F]).toAddSubgroup.index ∣ J.index := AddSubgroup.index_dvd_of_le hJm
    have h2 : (IsLocalRing.maximalIdeal 𝒪[F]).toAddSubgroup.index = qF F := rfl
    rw [h2] at h1
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hJ0) h1

  have hpos : 0 < M.mu ((OO.map am : AddSubgroup E) : Set E) := haOo.measure_pos M.mu ⟨0, (OO.map am).zero_mem⟩
  have hfin : M.mu ((OO.map am : AddSubgroup E) : Set E) < ⊤ :=
    lt_of_le_of_lt (measure_mono haO) hC.measure_lt_top
  have h7 : M.mu ((OO.map am : AddSubgroup E) : Set E) = c * M.mu (M.L.O : Set E) := by rw [hset, hc _ hO]
  have h8 : (c : ENNReal) * ((OO.map am).relIndex OO : ENNReal) = 1 := by
    have h9 : M.mu ((OO.map am : AddSubgroup E) : Set E) =
        (c * ((OO.map am).relIndex OO : ENNReal)) * M.mu ((OO.map am : AddSubgroup E) : Set E) := by
      conv_lhs => rw [h7]
      have : M.mu (M.L.O : Set E) = M.mu (OO : Set E) := rfl
      rw [this, hN, mul_assoc]
    have h10 : (1 : ENNReal) * M.mu ((OO.map am : AddSubgroup E) : Set E) =
        (c * ((OO.map am).relIndex OO : ENNReal)) * M.mu ((OO.map am : AddSubgroup E) : Set E) := by
      rw [one_mul]; exact h9
    exact ((ENNReal.mul_left_inj hpos.ne' hfin.ne).1 h10).symm
  have h11 : (c : ℝ) * ((OO.map am).relIndex OO : ℝ) = 1 := by
    have := congrArg ENNReal.toReal h8
    simpa using this
  rw [hm]
  have hNq : ((qF F : ℝ)) ^ 2 ≤ ((OO.map am).relIndex OO : ℝ) := by
    rw [e5]; push_cast
    have : (qF F : ℝ) ≤ (J.index : ℝ) := by exact_mod_cast hq
    nlinarith [Nat.cast_nonneg (α := ℝ) (qF F)]
  have hq0 : (0 : ℝ) < (qF F : ℝ) ^ 2 := by
    have := two_le_residue_card hOK
    positivity
  rw [le_inv_comm₀ (by
    rcases (NNReal.coe_nonneg c).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h11; exact absurd h11 zero_ne_one) hq0]
  have : ((c : ℝ))⁻¹ = ((OO.map am).relIndex OO : ℝ) := by
    exact inv_eq_of_mul_eq_one_right h11
  rw [this]; exact hNq
theorem ng_sum_castLE {n l : ℕ} (hl : l ≤ n) (g : Fin n → E) (hg : ∀ i : Fin n, l ≤ i.val → g i = 0) :
    ∑ i, g i = ∑ j : Fin l, g (Fin.castLE hl j) := by
  classical
  have h1 : ∑ j : Fin l, g (Fin.castLE hl j) = ∑ i ∈ Finset.univ.map (Fin.castLEEmb hl), g i := by
    rw [Finset.sum_map]; rfl
  rw [h1]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hg
  by_contra h
  push Not at h
  exact hi (Finset.mem_map.2 ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
theorem ng_minor {n l : ℕ} (hl : l ≤ n) (Lo Z Up : Matrix (Fin n) (Fin n) E)
    (hLo : ∀ a d, a < d → Lo a d = 0) (hLo1 : ∀ a, Lo a a = 1)
    (hUp : ∀ c b, b < c → Up c b = 0) (hUp1 : ∀ a, Up a a = 1) :
    ((Lo * Z * Up).submatrix (Fin.castLE hl) (Fin.castLE hl)).det =
      (Z.submatrix (Fin.castLE hl) (Fin.castLE hl)).det := by
  have hsub : (Lo * Z * Up).submatrix (Fin.castLE hl) (Fin.castLE hl) =
      Lo.submatrix (Fin.castLE hl) (Fin.castLE hl) * Z.submatrix (Fin.castLE hl) (Fin.castLE hl) *
        Up.submatrix (Fin.castLE hl) (Fin.castLE hl) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [ng_sum_castLE hl _ (fun e he => by
      rw [hUp e (Fin.castLE hl b) (by
        rw [Fin.lt_def]; exact lt_of_lt_of_le b.2 he), mul_zero])]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [ng_sum_castLE hl _ (fun d hd => by
      rw [hLo (Fin.castLE hl a) d (by
        rw [Fin.lt_def]; exact lt_of_lt_of_le a.2 hd), zero_mul])]
  have hT1 : (Lo.submatrix (Fin.castLE hl) (Fin.castLE hl)).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have h' : i < j := hij
    exact hLo _ _ (by rw [Fin.lt_def]; exact h')
  have hT2 : (Up.submatrix (Fin.castLE hl) (Fin.castLE hl)).BlockTriangular id := by
    intro i j hij
    have h' : j < i := hij
    exact hUp _ _ (by rw [Fin.lt_def]; exact h')
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hT1,
    Matrix.det_of_isUpperTriangular hT2]
  simp [hLo1, hUp1]
variable {H : HermSp M V} {r : ℕ}
theorem ng_Dl_term {P : FPair H r} {n n' : V ≃ₗ[E] V} (hn : n ∈ P.A.NSet) (hn' : n' ∈ P.B.NSet) (l : ℕ) :
    H.Dl (fun b => n (P.A.f b)) (fun b => n' (P.B.f b)) l = P.Dm l := by
  choose A h1 h2 h3 using N_row P.A hn
  choose B k1 k2 k3 using N_row P.B hn'
  unfold FPair.Dm HermSp.Dl
  by_cases hl : l ≤ r + 1
  · rw [dif_pos hl, dif_pos hl]
    have e : H.Zhat (fun b => n (P.A.f b)) (fun b => n' (P.B.f b)) =
        (Matrix.of fun a d => M.L.cj (A a d)) * H.Zhat P.A.f P.B.f * (Matrix.of fun c b => B b c) := by
      ext a b
      simp only [HermSp.Zhat, Matrix.of_apply, Matrix.mul_apply]
      rw [h3 a, k3 b, h_sum_left]
      simp only [h_sum_right]
      exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    rw [e]
    exact ng_minor hl _ _ _ (fun a d had => by simp [h1 a d had]) (fun a => by simp [h2 a])
      (fun c b hbc => by simp [k1 b c hbc]) (fun a => by simp [k2 a])
  · rw [dif_neg hl, dif_neg hl]
section Std
variable {Fr : FrameD H r} {L : Submodule M.L.O (H.Wb Fr.f)}
theorem ng_h_es_e (i b : Fin r) : H.h (Fr.es i) (Fr.e b) = if b = i then 1 else 0 := by
  show H.h (Fr.es i) (Fr.f b.castSucc) = _
  rw [H.h_herm (Fr.f b.castSucc) (Fr.es i), Fr.h_es]
  split_ifs <;> simp
theorem ng_prF_e (v : V) (b : Fin r) : H.h (Fr.prF v) (Fr.e b) = 0 := by
  classical
  unfold FrameD.prF
  rw [h_sub_left, h_sub_left, h_sum_left, h_sum_left]
  have z1 : ∑ i, H.h v (Fr.es i) * H.h (Fr.e i) (Fr.e b) = 0 :=
    Finset.sum_eq_zero (fun i _ => by
      rw [show H.h (Fr.e i) (Fr.e b) = 0 from Fr.h_iso _ _ (Or.inl (Fin.castSucc_lt_last i).ne), mul_zero])
  have z2 : ∑ i, H.h v (Fr.e i) * H.h (Fr.es i) (Fr.e b) = H.h v (Fr.e b) := by
    rw [Finset.sum_eq_single b]
    · rw [ng_h_es_e, if_pos rfl, mul_one]
    · intro i _ hi; rw [ng_h_es_e, if_neg (Ne.symm hi), mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [z1, z2]; ring
theorem ng_prF_es (v : V) (b : Fin r) : H.h (Fr.prF v) (Fr.es b) = 0 := by
  classical
  unfold FrameD.prF
  rw [h_sub_left, h_sub_left, h_sum_left, h_sum_left]
  have z1 : ∑ i, H.h v (Fr.es i) * H.h (Fr.e i) (Fr.es b) = H.h v (Fr.es b) := by
    rw [Finset.sum_eq_single b]
    · rw [show H.h (Fr.e b) (Fr.es b) = 1 from by have := Fr.h_es b b; rwa [if_pos rfl] at this, mul_one]
    · intro i _ hi
      rw [show H.h (Fr.e i) (Fr.es b) = 0 from by have := Fr.h_es i b; rwa [if_neg hi] at this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  have z2 : ∑ i, H.h v (Fr.e i) * H.h (Fr.es i) (Fr.es b) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [Fr.h_ss, mul_zero])
  rw [z1, z2]; ring
theorem ng_expand (v y : V) : H.h v y = ∑ a, H.h v (Fr.es a) * H.h (Fr.e a) y + H.h (Fr.prF v) y +
    ∑ a, H.h v (Fr.e a) * H.h (Fr.es a) y := by
  unfold FrameD.prF
  rw [h_sub_left, h_sub_left, h_sum_left, h_sum_left]; ring
theorem ng_prF_prF (v w : V) : H.h (Fr.prF v) w = H.h (Fr.prF v) (Fr.prF w) := by
  rw [H.h_herm w (Fr.prF v), ng_expand (Fr := Fr) w (Fr.prF v)]
  have z1 : ∑ a, H.h w (Fr.es a) * H.h (Fr.e a) (Fr.prF v) = 0 :=
    Finset.sum_eq_zero (fun a _ => by rw [H.h_herm (Fr.prF v) (Fr.e a), ng_prF_e, map_zero, mul_zero])
  have z2 : ∑ a, H.h w (Fr.e a) * H.h (Fr.es a) (Fr.prF v) = 0 :=
    Finset.sum_eq_zero (fun a _ => by rw [H.h_herm (Fr.prF v) (Fr.es a), ng_prF_es, map_zero, mul_zero])
  rw [z1, z2, zero_add, add_zero, ← H.h_herm]
theorem ng_gen_int (hL : Fr.IsInner L) {v w : V}
    (hv : (∀ a, H.h v (Fr.es a) ∈ M.L.O) ∧ (∀ a, H.h v (Fr.e a) ∈ M.L.O) ∧
      ∃ x : ↥(H.perp (H.X Fr.f)), (x : V) = Fr.prF v ∧ H.mkW Fr.f x ∈ L)
    (hw : (∀ a, H.h w (Fr.es a) ∈ M.L.O) ∧ (∀ a, H.h w (Fr.e a) ∈ M.L.O) ∧
      ∃ x : ↥(H.perp (H.X Fr.f)), (x : V) = Fr.prF w ∧ H.mkW Fr.f x ∈ L) : H.h v w ∈ M.L.O := by
  obtain ⟨v1, v2, x, hx, hxL⟩ := hv
  obtain ⟨w1, w2, y, hy, hyL⟩ := hw
  rw [ng_expand (Fr := Fr) v w, ng_prF_prF]
  refine M.L.O.add_mem (M.L.O.add_mem (M.L.O.sum_mem fun a _ => M.L.O.mul_mem (v1 a) ?_) ?_)
    (M.L.O.sum_mem fun a _ => M.L.O.mul_mem (v2 a) ?_)
  · rw [H.h_herm w (Fr.e a)]; exact Formalism.MainNotions.LocalModelPeriodLattices.cj_mem_O M.L _ (w2 a)
  · rw [← hx, ← hy]; exact (hL.2.1 x).1 hxL y hyL
  · rw [H.h_herm w (Fr.es a)]; exact Formalism.MainNotions.LocalModelPeriodLattices.cj_mem_O M.L _ (w1 a)
theorem ng_LamStd_int (hL : Fr.IsInner L) {v w : V} (hv : v ∈ Fr.LamStd L) (hw : w ∈ Fr.LamStd L) :
    H.h v w ∈ M.L.O := by
  have step : ∀ w', ((∀ a, H.h w' (Fr.es a) ∈ M.L.O) ∧ (∀ a, H.h w' (Fr.e a) ∈ M.L.O) ∧
      ∃ x : ↥(H.perp (H.X Fr.f)), (x : V) = Fr.prF w' ∧ H.mkW Fr.f x ∈ L) →
      ∀ v', v' ∈ Fr.LamStd L → H.h v' w' ∈ M.L.O := by
    intro w' hw' v' hv'
    unfold FrameD.LamStd at hv'
    induction hv' using Submodule.span_induction with
    | mem v hv => exact ng_gen_int hL hv hw'
    | zero => rw [H.h_zero_left]; exact M.L.O.zero_mem
    | add x y _ _ hx hy => rw [H.h_add_left]; exact M.L.O.add_mem hx hy
    | smul c x _ hx =>
      have : H.h (c • x) w' = (c : E) * H.h x w' := H.h_smul_left (c : E) x _
      rw [this]; exact M.L.O.mul_mem c.2 hx
  rw [H.h_herm w v]
  apply Formalism.MainNotions.LocalModelPeriodLattices.cj_mem_O
  unfold FrameD.LamStd at hw
  induction hw using Submodule.span_induction with
  | mem w hw => rw [H.h_herm v w]; exact Formalism.MainNotions.LocalModelPeriodLattices.cj_mem_O M.L _ (step w hw v hv)
  | zero => rw [H.h_zero_left]; exact M.L.O.zero_mem
  | add x y _ _ hx hy => rw [H.h_add_left]; exact M.L.O.add_mem hx hy
  | smul c x _ hx =>
    have : H.h (c • x) v = (c : E) * H.h x v := H.h_smul_left (c : E) x _
    rw [this]; exact M.L.O.mul_mem c.2 hx
end Std
theorem ng_norm_om {P : FPair H r} (hOK : M.OK) (t : Term V M r) : ‖om P t‖ = 1 := by
  unfold om FrameD.psiOf
  rw [norm_mul, norm_inv, norm_basic_character_eq_one hOK, norm_basic_character_eq_one hOK]
  simp
theorem ng_gram_base (P : FPair H r) : (H.gram (Sum.elim P.A.f P.B.f)).det = (-1) ^ (r + 1) * P.Gv := by
  set c : E →+* E := (M.L.cj : E ≃ₐ[F] E).toAlgHom.toRingHom with hc
  have hcx : ∀ x, c x = M.L.cj x := fun _ => rfl
  set Zh := H.Zhat P.A.f P.B.f with hZh
  have hG : H.gram (Sum.elim P.A.f P.B.f) =
      Matrix.fromBlocks (Matrix.diagonal fun i => if i = Fin.last r then -(algebraMap F E P.A.T) else 0) Zh
        (Zh.transpose.map c) (Matrix.diagonal fun i => if i = Fin.last r then -(algebraMap F E P.B.T) else 0) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · simp only [HermSp.gram, Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab
        by_cases ha : a = Fin.last r
        · subst ha; simp [P.A.h_zz]
        · simp [ha, P.A.h_iso a a (Or.inl ha)]
      · rw [if_neg hab]
        by_cases ha : a = Fin.last r
        · exact P.A.h_iso b a (Or.inl (fun h => hab (by rw [ha, h])))
        · exact P.A.h_iso b a (Or.inr ha)
    · simp [HermSp.gram, hZh, HermSp.Zhat]
    · simp only [HermSp.gram, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.map_apply,
        Matrix.transpose_apply, hZh, HermSp.Zhat, hcx]
      exact H.h_herm _ _
    · simp only [HermSp.gram, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab
        by_cases ha : a = Fin.last r
        · subst ha; simp [P.B.h_zz]
        · simp [ha, P.B.h_iso a a (Or.inl ha)]
      · rw [if_neg hab]
        by_cases ha : a = Fin.last r
        · exact P.B.h_iso b a (Or.inl (fun h => hab (by rw [ha, h])))
        · exact P.B.h_iso b a (Or.inr ha)
  rw [hG, Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.gramDetGen E r (Zh.transpose.map c) Zh]
  have d1 : (Zh.transpose.map c).det = M.L.cj Zh.det := by
    rw [← hcx, RingHom.map_det, ← Matrix.det_transpose]
    rfl
  have d2 : ((Zh.transpose.map c).submatrix Fin.castSucc Fin.castSucc).det =
      M.L.cj (Zh.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [← hcx, RingHom.map_det, ← Matrix.det_transpose]
    rfl
  have e1 : P.Dm (r + 1) = Zh.det := by
    unfold FPair.Dm HermSp.Dl
    rw [dif_pos le_rfl]
    rfl
  have e2 : P.Dm r = (Zh.submatrix Fin.castSucc Fin.castSucc).det := by
    unfold FPair.Dm HermSp.Dl
    rw [dif_pos (Nat.le_succ r)]
    rfl
  rw [d1, d2]
  unfold FPair.Gv HermSp.Gdet HermSp.normE
  change _ = (-1) ^ (r + 1) * (P.Dm (r + 1) * M.L.cj (P.Dm (r + 1)) - algebraMap F E (P.A.T * P.B.T) * (P.Dm r * M.L.cj (P.Dm r)))
  rw [e1, e2, map_mul]
  ring
theorem ng_theta_mem (M : Model F E) : ∃ a : 𝒪[F], (a : F) = theta M ∧ (a : F) ≠ 0 := by
  unfold theta
  split
  · exact ⟨1, rfl, one_ne_zero⟩
  · rename_i g _
    exact ⟨g.q, rfl, fun h => g.q_irr.ne_zero (Subtype.ext h)⟩
theorem ng_gram_MM (t : Term V M r) :
    (H.gram (H.MMfam t)).det =
      algebraMap F E (((theta M)⁻¹) ^ (2 * (r + 1))) * (H.gram (Sum.elim t.f t.f')).det := by
  rcases hs : M.split with _ | g
  · have hm : H.MMfam t = Sum.elim t.f t.f' := by
      unfold HermSp.MMfam
      split
      · rfl
      · rename_i g hg
        rw [hs] at hg
        cases hg
    rw [hm, theta_eq_one hs]; simp
  · have hm : H.MMfam t = Sum.elim t.f (fun a => algebraMap F E ((g.q : F)⁻¹) • (t.f' a - t.f a)) := by
      unfold HermSp.MMfam
      split
      · rename_i hg
        rw [hs] at hg
        cases hg
      · rename_i g' hg
        rw [hs] at hg
        cases hg
        rfl
    have hθ : theta M = (g.q : F) := by
      unfold theta
      split
      · rename_i hg
        rw [hs] at hg
        cases hg
      · rename_i g' hg
        rw [hs] at hg
        cases hg
        rfl
    set c : E := algebraMap F E ((g.q : F)⁻¹) with hc
    rw [hm, hθ, gram_det_change (Sum.elim t.f t.f') _
      (Matrix.fromBlocks 1 0 (-(c • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) E))) (c • 1))]
    · rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, one_mul,
        mul_one, map_pow, hc, AlgEquiv.commutes, map_pow]
      ring
    · classical
      rintro (a | a)
      · simp [Fintype.sum_sum_type, Matrix.one_apply]
      · simp [Fintype.sum_sum_type, Matrix.one_apply, smul_sub]
        abel
theorem ng_smulLat {c c' : E} (hcc : c' * c = 1) {abelian₂ : Submodule M.L.O V} {x : V} (hx : x ∈ H.smulLat c abelian₂) :
    c' • x ∈ abelian₂ := by
  unfold HermSp.smulLat at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    show c' • c • v ∈ abelian₂
    rw [smul_smul, hcc, one_smul]; exact hv
  | zero => rw [smul_zero]; exact abelian₂.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact abelian₂.add_mem hx hy
  | smul o x _ hx =>
    have : c' • (o • x) = o • (c' • x) := by
      show c' • ((o : E) • x) = (o : E) • (c' • x)
      rw [smul_smul, smul_smul, mul_comm]
    rw [this]; exact abelian₂.smul_mem o hx
theorem ng_det_mem {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι E) (h : ∀ a b, G a b ∈ M.L.O) :
    G.det ∈ M.L.O := by
  let G₀ : Matrix ι ι M.L.O := fun a b => ⟨G a b, h a b⟩
  have hG₀ : G = G₀.map M.L.O.subtype := by ext a b; rfl
  rw [hG₀, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact G₀.det.2
variable {P : FPair H r}
theorem ng_term_int {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) {v w : V} (hv : v ∈ t.abelian₂)
    (hw : w ∈ t.abelian₂) : H.h v w ∈ M.L.O := by
  obtain ⟨_, _, ⟨n, hn, hf, hL⟩, _, _⟩ := ht
  have hnU := (mem_NSet_of_mem_N P.A hn).1
  rw [hL] at hv hw
  obtain ⟨v0, hv0, rfl⟩ := hv
  obtain ⟨w0, hw0, rfl⟩ := hw
  show H.h (n v0) (n w0) ∈ _
  rw [hnU]
  exact ng_LamStd_int d.hL hv0 hw0
theorem ng_term_f {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) (b : Fin (r + 1)) :
    t.f b ∈ t.abelian₂ ∧ t.f' b ∈ t.abelian₂ := by
  obtain ⟨_, _, ⟨n, hn, hf, hL⟩, ⟨n', hn', hf', hL'⟩, _⟩ := ht
  constructor
  · rw [hf, hL]; exact ⟨P.A.f b, f_mem_LamStd d.hL b, rfl⟩
  · rw [hf', hL']; exact ⟨P.B.f b, f_mem_LamStd d.hL' b, rfl⟩
theorem ng_term_MM {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) (j : Fin (r + 1) ⊕ Fin (r + 1)) :
    H.MMfam t j ∈ t.abelian₂ := by
  have hf := ng_term_f ht
  rcases hs : M.split with _ | g
  · have hm : H.MMfam t = Sum.elim t.f t.f' := by
      unfold HermSp.MMfam
      split
      · rfl
      · rename_i g hg
        rw [hs] at hg
        cases hg
    rw [hm]
    rcases j with b | b
    · exact (hf b).1
    · exact (hf b).2
  · have hm : H.MMfam t = Sum.elim t.f (fun a => algebraMap F E ((g.q : F)⁻¹) • (t.f' a - t.f a)) := by
      unfold HermSp.MMfam
      split
      · rename_i hg
        rw [hs] at hg
        cases hg
      · rename_i g' hg
        rw [hs] at hg
        cases hg
        rfl
    rw [hm]
    rcases j with b | b
    · exact (hf b).1
    · have hq : (g.q : F) ≠ 0 := fun h => g.q_irr.ne_zero (Subtype.ext h)
      exact ng_smulLat (H := H) (by rw [← map_mul, inv_mul_cancel₀ hq, map_one]) ((ht.2.2.2.2 g hs).1 b)
theorem ng_term_gram {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) :
    (H.gram (H.MMfam t)).det = (H.gram P.MMgen).det := by
  obtain ⟨_, _, ⟨n, hn, hf, hL⟩, ⟨n', hn', hf', hL'⟩, _⟩ := ht
  obtain ⟨A, hA, hA'⟩ := N_matrix P.A (mem_NSet_of_mem_N P.A hn)
  obtain ⟨B, hB, hB'⟩ := N_matrix P.B (mem_NSet_of_mem_N P.B hn')
  unfold FPair.MMgen
  rw [ng_gram_MM, ng_gram_MM]
  congr 1
  show _ = (H.gram (Sum.elim P.A.f P.B.f)).det
  rw [gram_det_change (Sum.elim P.A.f P.B.f) (Sum.elim t.f t.f') (Matrix.fromBlocks A 0 0 B)]
  · rw [Matrix.det_fromBlocks_zero₂₁, hA, hB]; simp
  · rintro (a | a)
    · simp [Fintype.sum_sum_type, hf, hA' a]
    · simp [Fintype.sum_sum_type, hf', hB' a]
theorem ng_term_Dm {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) (l : ℕ) : P.Dm l ∈ M.L.O := by
  have hint := fun v hv w hw => ng_term_int ht (v := v) (w := w) hv hw
  have hff := ng_term_f ht
  obtain ⟨_, _, ⟨n, hn, hf, hL⟩, ⟨n', hn', hf', hL'⟩, _⟩ := ht
  rw [← ng_Dl_term (mem_NSet_of_mem_N P.A hn) (mem_NSet_of_mem_N P.B hn') l, ← hf, ← hf']
  unfold HermSp.Dl
  split_ifs with hl
  · exact ng_det_mem _ (fun a b => hint _ (hff _).2 _ (hff _).1)
  · exact M.L.O.zero_mem
theorem ng_G_unit (hG : P.Gv ≠ 0) : IsUnit P.Gv := by
  have hfix : M.L.cj P.Gv = P.Gv := by
    unfold FPair.Gv HermSp.Gdet HermSp.normE
    simp only [map_sub, map_mul, M.L.cj_cj, AlgEquiv.commutes]
    ring
  obtain ⟨a, ha⟩ := (M.L.cj_fix _).1 hfix
  have ha0 : a ≠ 0 := fun h => hG (by rw [← ha, h, map_zero])
  rw [← ha]
  exact ha0.isUnit.map (algebraMap F E)
theorem ng_gramMM_unit (hG : P.Gv ≠ 0) : IsUnit (H.gram P.MMgen).det := by
  obtain ⟨a, ha, ha0⟩ := ng_theta_mem M
  unfold FPair.MMgen
  rw [ng_gram_MM]
  show IsUnit (_ * (H.gram (Sum.elim P.A.f P.B.f)).det)
  rw [ng_gram_base]
  refine IsUnit.mul (IsUnit.map (algebraMap F E) ?_) (IsUnit.mul (IsUnit.pow _ isUnit_one.neg) (ng_G_unit hG))
  rw [← ha]
  exact (pow_ne_zero _ (inv_ne_zero ha0)).isUnit
theorem ng_factors (hOK : M.OK) (hG : P.Gv ≠ 0) {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) :
    (0 < M.modK (algebraMap F E (theta M)) ∧ M.modK (algebraMap F E (theta M)) ≤ 1) ∧
    (0 < M.modK (H.gram P.MMgen).det ∧ M.modK (H.gram P.MMgen).det ≤ 1) ∧
    (0 < ∏ l ∈ P.ends, M.modK (P.Dm l * M.L.cj (P.Dm l)) ∧
      ∏ l ∈ P.ends, M.modK (P.Dm l * M.L.cj (P.Dm l)) ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha, ha0⟩ := ng_theta_mem M
    have h := ng_modK hOK (x := algebraMap F E (theta M)) (by rw [← ha]; exact ha0.isUnit.map _)
    exact ⟨h.1, h.2 (by rw [← ha]; exact Formalism.MainNotions.LocalModelPeriodLattices.algebraMap_mem_O M.L a)⟩
  · have h := ng_modK hOK (ng_gramMM_unit (P := P) hG)
    refine ⟨h.1, h.2 ?_⟩
    rw [← ng_term_gram ht]
    exact ng_det_mem _ (fun a b => ng_term_int ht (ng_term_MM ht _) (ng_term_MM ht _))
  · have hl : ∀ l ∈ P.ends, 0 < M.modK (P.Dm l * M.L.cj (P.Dm l)) ∧ M.modK (P.Dm l * M.L.cj (P.Dm l)) ≤ 1 := by
      intro l hl
      have hu : IsUnit (P.Dm l) := by
        unfold FPair.ends at hl
        exact (((@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hl).2).2
      have h := ng_modK hOK (hu.mul (hu.map M.L.cj))
      exact ⟨h.1, h.2 (M.L.O.mul_mem (ng_term_Dm ht l) (Formalism.MainNotions.LocalModelPeriodLattices.cj_mem_O M.L _ (ng_term_Dm ht l)))⟩
    exact ⟨Finset.prod_pos (fun l h => (hl l h).1),
      Finset.prod_le_one (fun l h => (hl l h).1.le) (fun l h => (hl l h).2)⟩
omit [TopologicalSpace E] [MeasurableSpace E] [CommRing E] in
theorem ng_real_q {a b c q : ℝ} (hq : 0 < q) (a0 : 0 < a) (a1 : a ≤ 1) (b0 : 0 < b) (b1 : b ≤ 1) (c0 : 0 < c) (c1 : c ≤ 1)
    (h : a ≤ (q ^ 2)⁻¹ ∨ b ≤ (q ^ 2)⁻¹) : q ≤ (a * b * c) ^ (-(1 / 2 : ℝ)) := by
  have hx : a * b * c ≤ (q ^ 2)⁻¹ := by
    rcases h with h | h
    · calc a * b * c ≤ a * 1 * 1 := by gcongr
        _ = a := by ring
        _ ≤ _ := h
    · calc a * b * c ≤ 1 * b * 1 := by gcongr
        _ = b := by ring
        _ ≤ _ := h
  have e : ((q ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) = q := by
    rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv, ← Real.sqrt_eq_rpow, Real.sqrt_sq hq.le]
  calc q = ((q ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) := e.symm
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) hx (by norm_num)
theorem ng_q_le_Hp (hOK : M.OK) (hG : P.Gv ≠ 0) {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t)
    (hB : BBne (H := H) t) : (qF F : ℝ) ≤ P.Hp := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ := ng_factors hOK hG ht
  have hq : (0 : ℝ) < qF F := by
    have := two_le_residue_card hOK
    exact_mod_cast (by omega : 0 < qF F)
  have hnt := Formalism.MainNotions.LocalModelPeriodLattices.nontrivial_E M.L
  unfold FPair.Hp
  refine ng_real_q hq a0 a1 b0 b1 c0 c1 ?_
  rcases hs : M.split with _ | g
  · right
    have hfix : M.L.cj P.Gv = P.Gv := by
      unfold FPair.Gv HermSp.Gdet HermSp.normE
      simp only [map_sub, map_mul, M.L.cj_cj, AlgEquiv.commutes]
      ring
    obtain ⟨a, ha⟩ := (M.L.cj_fix _).1 hfix
    have hdet : (H.gram P.MMgen).det = algebraMap F E ((-1) ^ (r + 1) * a) := by
      rw [gram_det_eq P hs, ← ha, map_mul, map_pow, map_neg, map_one]
    have hmem : (H.gram P.MMgen).det ∈ M.L.O := by
      rw [← ng_term_gram ht]
      exact ng_det_mem _ (fun a b => ng_term_int ht (ng_term_MM ht _) (ng_term_MM ht _))
    have haO : (-1) ^ (r + 1) * a ∈ 𝒪[F] := Formalism.MainNotions.LocalModelPeriodLattices.mem_OF_of_mem_O M.L _ (by rw [← hdet]; exact hmem)
    have ha0 : (-1) ^ (r + 1) * a ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (fun h => hG ?_)
      rw [← ha, h, map_zero]
    rw [hdet]
    refine ng_modK_nonunit hOK ⟨_, haO⟩ ha0 (fun hu => ?_)
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    refine not_BBne_of (ng_term_MM ht) (fun v hv j => ng_term_int ht hv (ng_term_MM ht j)) ?_ hB
    rw [ng_term_gram ht]
    refine ⟨hmem, algebraMap F E (y : F), Formalism.MainNotions.LocalModelPeriodLattices.algebraMap_mem_O M.L y, ?_⟩
    rw [hdet, ← map_mul]
    have : ((-1) ^ (r + 1) * a) * (y : F) = 1 := congrArg Subtype.val hy
    rw [this, map_one]
  · left
    have hθ : theta M = (g.q : F) := by
      unfold theta
      split
      · rename_i hg
        rw [hs] at hg
        cases hg
      · rename_i g' hg
        rw [hs] at hg
        cases hg
        rfl
    rw [hθ]
    exact ng_modK_nonunit hOK g.q (fun h => g.q_irr.ne_zero (Subtype.ext h)) g.q_irr.not_isUnit
def NgOrth (P : FPair H r) (k : V) : Prop := (∀ b, H.h k (P.A.f b) = 0) ∧ ∀ b, H.h k (P.B.f b) = 0
def NGOneClass (P : FPair H r) : Prop :=
  ∀ n₁ ∈ P.A.N, ∀ n₁' ∈ P.B.N, ∀ n₂ ∈ P.A.N, ∀ n₂' ∈ P.B.N,
    (∀ a b, H.h (n₁' (P.B.f b)) (n₁ (P.A.f a)) ∈ M.L.O) → (∀ a b, H.h (n₂' (P.B.f b)) (n₂ (P.A.f a)) ∈ M.L.O) →
    ∃ s ∈ P.St,
      Submodule.span M.L.O (Set.range fun b => s (n₁ (P.A.f b))) = Submodule.span M.L.O (Set.range fun b => n₂ (P.A.f b)) ∧
      Submodule.span M.L.O (Set.range fun b => s (n₁' (P.B.f b))) = Submodule.span M.L.O (Set.range fun b => n₂' (P.B.f b))
def NGMassOne (P : FPair H r) : Prop := ∀ (d : Datum P) (t : Term V M r), IsTermOver P d t → mu P t = 1
def ngM (f f' : Fin (r + 1) → V) : Submodule M.L.O V := Submodule.span M.L.O (Set.range (Sum.elim f f'))
def ngME (P : FPair H r) : Submodule E V := Submodule.span E (Set.range (Sum.elim P.A.f P.B.f))
def NGBaseInt (P : FPair H r) : Prop := ∀ a b, H.h (P.B.f b) (P.A.f a) ∈ M.L.O
def NGUnimod (P : FPair H r) : Prop :=
  ∀ s ∈ P.St, volRel (P.K0.map (MulAut.conj s).toMonoidHom) P.K0 = 1
def ngLm (e : ℕ → ℕ → E) (l : ℕ) : E := (Matrix.of fun a b : Fin l => e a b).det
def ngW (E : Type) [CommRing E] (s : ℕ) : Matrix (Fin s) (Fin s) E :=
  Matrix.of fun a b => if a.val + b.val + 1 = s then 1 else 0
def NGOrbit0 (P : FPair H r) : Prop :=
  ∀ n ∈ P.A.N, ∀ n' ∈ P.B.N, (∀ a b, H.h (n' (P.B.f b)) (n (P.A.f a)) ∈ M.L.O) →
    ∃ s ∈ P.St,
      Submodule.span M.L.O (Set.range fun b => s (P.A.f b)) = Submodule.span M.L.O (Set.range fun b => n (P.A.f b)) ∧
      Submodule.span M.L.O (Set.range fun b => s (P.B.f b)) = Submodule.span M.L.O (Set.range fun b => n' (P.B.f b))
structure NGCore2 (k : ℕ) (R : Reps P) (d0 : Datum P) (c : ℕ) (S : Term V M r → Prop) where
  Ds : Finset R.RD
  off : ∀ d : R.RD, d ∉ Ds → R.RT d.1 = ∅
  summ : ∀ d : R.RD, Summable (fun t : R.RT d.1 => mu P t.1)
  Ty : Type
  fin : Fintype Ty
  typ : Term V M r → Ty
  be : Ty → ℝ
  I : Ty → ℝ
  card : (Fintype.card Ty : ℝ) ≤ P.Hp ^ (c * (r + 1) ^ 2)
  be1 : ∀ τ, 1 ≤ be τ
  I0 : ∀ τ, 0 ≤ I τ
  Ibe : ∀ τ, I τ ≤ be τ
  c2 : ∀ (τ : Ty) (d : Ds), massS R d.1.1 (fun t => S t ∧ typ t = τ) ≤ P.Hp ^ (c * (r + 1) ^ 2) * I τ ^ (k - 1)
  c1 : ∀ τ : Ty, ∑ d : Ds, Datum.wt d0 d.1.1 * massS R d.1.1 (fun t => S t ∧ typ t = τ) ≤
    P.Hp ^ (c * (r + 1) ^ 2) * (be τ ^ (k - 1))⁻¹ * ∑ d : Ds, Datum.wt d0 d.1.1 * ∑' t : R.RT d.1.1, mu P t.1
structure NGCore1 (k : ℕ) (R : Reps P) (d0 : Datum P) (c : ℕ) (C₀ : ℝ) extends
    NGCore2 k R d0 c (BBne (H := H)) where
  isBe : Ty → Prop
  Ial : ∀ τ, ¬ isBe τ → I τ ≤ be τ / (qF F : ℝ)
  e : ∀ (τ : Ty) (d : Ds), isBe τ → ‖amp R d.1.1 (fun t => BBne (H := H) t ∧ typ t = τ)‖ ≤
    C₀ * (qF F : ℝ) ^ (1 - ((k : ℤ) - 2 * r - 3)) * massS R d.1.1 (fun t => BBne (H := H) t ∧ typ t = τ)
def NGCore2.toSteps {k : ℕ} {R : Reps P} {d0 : Datum P} {c : ℕ} {S : Term V M r → Prop} (X : NGCore2 k R d0 c S)
    (hOK : M.OK) (hH : 1 ≤ P.Hp) : NGSteps2 k R d0 c S where
  Ds := X.Ds
  off := X.off
  summ := X.summ
  om1 := ng_norm_om hOK
  Ty := X.Ty
  fin := X.fin
  typ := X.typ
  be := X.be
  I := X.I
  H1 := hH
  card := X.card
  be1 := X.be1
  I0 := X.I0
  Ibe := X.Ibe
  c2 := X.c2
  c1 := X.c1
def NGCore1.toSteps {k : ℕ} {R : Reps P} {d0 : Datum P} {c : ℕ} {C₀ : ℝ} (X : NGCore1 k R d0 c C₀)
    (hOK : M.OK) (hG : P.Gv ≠ 0) (hH : 1 ≤ P.Hp) (hk : 4 * r + 7 ≤ k) : NGSteps1 k R d0 c C₀ where
  toNGSteps2 := X.toNGCore2.toSteps hOK hH
  hk := hk
  q2 := two_le_residue_card hOK
  qH := fun ⟨d, t, ht, hB⟩ => ng_q_le_Hp hOK hG ((R.hRT d.1).1 ht) hB
  isBe := X.isBe
  Ial := X.Ial
  e := X.e
end NGa
def NGStepsAll' (k r c : ℕ) (C₀ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Loc.Model F E), M.OK →
    ∀ (V : Type) [AddCommGroup V] [Module E V] (H : Loc.HermSp M V),
      Module.finrank E V = k + 2 * r + 1 →
      ∀ P : LocNG.FPair H r, P.RelG (LocNG.theta M) → (∃ (d : Datum P) (t : Term V M r), IsTermOver P d t) →
        (∀ (R : Reps P) (d0 : Datum P), Nonempty (NGCore1 k R d0 c C₀) ∧
            Nonempty (NGCore2 k R d0 c (fun t => ¬ BBne (H := H) t)) ∧ Nonempty (NGCore2 k R d0 c (fun _ => True))) ∧
          (P.PrimeTo → ∀ R : Reps P, NGEqStep' P R)
def NGLeft (k r c : ℕ) (C₀ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Loc.Model F E), M.OK →
    ∀ (V : Type) [AddCommGroup V] [Module E V] (H : Loc.HermSp M V),
      Module.finrank E V = k + 2 * r + 1 →
      ∀ P : LocNG.FPair H r, P.RelG (LocNG.theta M) → (∃ (d : Datum P) (t : Term V M r), IsTermOver P d t) →
        (P.PrimeTo → NGOrbit0 P ∧ NGUnimod P) ∧
        (¬ P.PrimeTo → ∀ (R : Reps P) (d0 : Datum P), Nonempty (NGCore1 k R d0 c C₀) ∧
            Nonempty (NGCore2 k R d0 c (fun t => ¬ BBne (H := H) t)) ∧ Nonempty (NGCore2 k R d0 c (fun _ => True)))
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
section NGb
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
def NgLow {R : Type} [Zero R] [One R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ a b, a < b → A a b = 0) ∧ ∀ a, A a a = 1
def NgUp {R : Type} [Zero R] [One R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ a b, b < a → A a b = 0) ∧ ∀ a, A a a = 1
def NGMat (P : FPair H r) : Prop :=
  ∀ Lo Up : Matrix (Fin (r + 1)) (Fin (r + 1)) E, NgLow Lo → NgUp Up →
    (∀ a b, (Lo * H.Zhat P.A.f P.B.f * Up) a b ∈ M.L.O) →
    ∃ A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E, NgLow A ∧ NgUp A' ∧ (∀ a b, A a b ∈ M.L.O) ∧ (∀ a b, A' a b ∈ M.L.O) ∧
      A * (Lo * H.Zhat P.A.f P.B.f * Up) * A' = H.Zhat P.A.f P.B.f
end NGb
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
section Mat
variable {E : Type} [CommRing E] {n : ℕ}
def NgmLow (A : Matrix (Fin n) (Fin n) E) : Prop := (∀ a, A a a = 1) ∧ ∀ a b, a < b → A a b = 0
def NgmUp (A : Matrix (Fin n) (Fin n) E) : Prop := (∀ a, A a a = 1) ∧ ∀ a b, b < a → A a b = 0
def NgmInt (O : Subring E) (A : Matrix (Fin n) (Fin n) E) : Prop := ∀ a b, A a b ∈ O
def ngmMono (σ : Fin n → Fin n) (t : Fin n → E) : Matrix (Fin n) (Fin n) E := fun a b => if b = σ a then t a else 0
def NgmLP (O : Subring E) (A B : Matrix (Fin n) (Fin n) E) : Prop :=
  NgmLow A ∧ NgmInt O A ∧ NgmLow B ∧ NgmInt O B ∧ A * B = 1 ∧ B * A = 1
def NgmUP (O : Subring E) (A B : Matrix (Fin n) (Fin n) E) : Prop :=
  NgmUp A ∧ NgmInt O A ∧ NgmUp B ∧ NgmInt O B ∧ A * B = 1 ∧ B * A = 1
def ngmR (p : Fin n) (v : Fin n → E) : Matrix (Fin n) (Fin n) E := fun a a' => if a' = p then v a else 0
def ngmC (c : Fin n) (u : Fin n → E) : Matrix (Fin n) (Fin n) E := fun b' b => if b' = c then u b else 0
def NgmInv (σ : Fin n → Fin n) (i : ℕ) (Lo Up : Matrix (Fin n) (Fin n) E) : Prop :=
  NgmLow Lo ∧ NgmUp Up ∧ (∀ a a' : Fin n, a'.val < i → a ≠ a' → Lo a a' = 0) ∧
    (∀ a' b : Fin n, a'.val < i → b ≠ σ a' → Up (σ a') b = 0) ∧ (∀ a' b' : Fin n, a'.val < i → b' ≠ σ a' → Up b' (σ a') = 0)
end Mat
section Pt
open Formalism.MainNotions.S.Loc
variable {E : Type} [CommRing E]
def ngmSig : List (Eˣ × ℕ+) → ℕ → ℕ
  | [], i => i
  | (_, s) :: bs, i => if i < (s : ℕ) then (s : ℕ) - 1 - i else (s : ℕ) + ngmSig bs (i - s)
def ngmT : List (Eˣ × ℕ+) → ℕ → Eˣ
  | [], _ => 1
  | (t, s) :: bs, i => if i < (s : ℕ) then t else ngmT bs (i - s)
end Pt
section NGc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
end NGc
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
section NGc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
section Glue
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def ngsC (H : HermSp M V) (m : ι → V) (v : V) : ι → E := (H.gram m)⁻¹.mulVec (fun j => H.h v (m j))
theorem ngsC_add (m : ι → V) (v w : V) : ngsC H m (v + w) = ngsC H m v + ngsC H m w := by
  unfold ngsC
  rw [← Matrix.mulVec_add]
  congr 1
  funext j
  exact H.h_add_left _ _ _
theorem ngsC_smul (m : ι → V) (c : E) (v : V) : ngsC H m (c • v) = c • ngsC H m v := by
  unfold ngsC
  rw [← Matrix.mulVec_smul]
  congr 1
  funext j
  exact H.h_smul_left _ _ _
def ngsT (H : HermSp M V) (m m' : ι → V) : V →ₗ[E] V where
  toFun v := v - ∑ i, ngsC H m v i • m i + ∑ i, ngsC H m v i • m' i
  map_add' v w := by
    simp only [ngsC_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c v := by
    simp only [ngsC_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum, smul_add, smul_sub]
end Glue
variable {P : FPair H r}
end NGc
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.MainNotions.S.LocNG
section Grp
variable {G : Type*} [Group G]
end Grp
section Lat
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
def NguFinRep (M : Model F E) (c : E) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (rep : Q → E), ∀ o ∈ M.L.O, ∃ q, ∃ o' ∈ M.L.O, o - rep q = c * o'
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
end Lat
section Left
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc ValuativeRel
def NGLeft1 (k r c : ℕ) (C₀ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Loc.Model F E), M.OK →
    ∀ (V : Type) [AddCommGroup V] [Module E V] (H : Loc.HermSp M V),
      Module.finrank E V = k + 2 * r + 1 →
      ∀ P : LocNG.FPair H r, P.RelG (LocNG.theta M) → (∃ (d : Datum P) (t : Term V M r), IsTermOver P d t) →
        (P.PrimeTo → NGOrbit0 P) ∧
        (¬ P.PrimeTo → ∀ (R : Reps P) (d0 : Datum P), Nonempty (NGCore1 k R d0 c C₀) ∧
            Nonempty (NGCore2 k R d0 c (fun t => ¬ BBne (H := H) t)) ∧ Nonempty (NGCore2 k R d0 c (fun _ => True)))
end Left
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
section NGe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
end NGe
end Formalism.MainNotions.KappaEndpoints
end
noncomputable section
namespace Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
section NGf
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
end NGf
section Left2
def NGLeft2 (k r c : ℕ) (C₀ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Loc.Model F E), M.OK →
    ∀ (V : Type) [AddCommGroup V] [Module E V] (H : Loc.HermSp M V),
      Module.finrank E V = k + 2 * r + 1 →
      ∀ P : LocNG.FPair H r, P.RelG (LocNG.theta M) → (∃ (d : Datum P) (t : Term V M r), IsTermOver P d t) →
        ¬ P.PrimeTo → ∀ (R : Reps P) (d0 : Datum P), Nonempty (NGCore1 k R d0 c C₀) ∧
            Nonempty (NGCore2 k R d0 c (fun t => ¬ BBne (H := H) t)) ∧ Nonempty (NGCore2 k R d0 c (fun _ => True))
end Left2
end Formalism.MainNotions.KappaEndpoints
end


