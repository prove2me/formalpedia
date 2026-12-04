-- Prove2me | Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T04:07:28.652728+00:00
-- url     : https://prove2.me/theorems/3c7e3145-6fa8-5bd2-847c-d9a7804c367d
-- title:
--   Partner Count
-- statement:
--   Definitions and structural lemmas for Partner Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCount.lean

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_52.hex_6d.Thm_PI_GGConvScalarW_IsUTm_mul
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_49.hex_36.Thm_PI_TCS_UT_mul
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Defs
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp)
def AtMat (w : Point D.host.E (D.R.rS + 1)) (Z : PairVal.MatR D) : Prop :=
  ∃ L U : PairVal.MatR D, IsLoUni L ∧ IsUpUni U ∧ ZhatOM Z = L * ptMat w * U
def tupZ (u u' : D.what₂.Word) (Z : PairVal.MatR D) (p : PlF D) : Set (MatP D p) :=
  kkOrb M p (CntLocal.ZZP (M := M) δ u u' p Z * LsDatumB.sgnP p)
variable {M δ}
variable {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def frPart (γ : TermDef.Term D u u' F0 what₂) (Z : PairVal.MatR D) :
    Set (Set (LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))) :=
  {O | ∃ F' ∈ CntLocal.EZ (D := D) ((Tu D u' : ℕ) : D.host.E) F0 γ.lam Z,
    (∃ γ' : TermDef.Term D u u' F0 what₂, Corank.TermScal D γ γ' ∧
      Rep γ'.lam (lf D F0) (PD D γ'.lam (lf D F0) u') γ'.cls F') ∧
    O = {F'' | F'' ∈ CntLocal.EZ (D := D) ((Tu D u' : ℕ) : D.host.E) F0 γ.lam Z ∧ CntLocal.NilradicalFlagMoved F0 γ.lam F' F''}}
end Defs
section Steps
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
def Restr : Prop :=
  ∀ (γ' : TermDef.Term D u u' F0 what₂) (w' : Point D.host.E (D.R.rS + 1)), EligAt γ' w' →
    {p | locT M δ γ' p ≠ x0L M δ (D.mem u).A.T (D.mem u').A.T p w'}.Finite
def Exist : Prop :=
  ∀ w' : Point D.host.E (D.R.rS + 1), Gpt (D.mem u).A.T (D.mem u').A.T w' ≠ 0 →
  ∀ x : Rst (fun p => x0L M δ (D.mem u).A.T (D.mem u').A.T p w'),
    (∀ p, IsLCls M δ (D.mem u).A.T (D.mem u').A.T p w' (x.1 p)) →
    ∃ Z : PairVal.MatR D, AtMat w' Z ∧ tupZ M δ u u' Z = x.1
def SumFr : Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w →
  ∀ w' : Point D.host.E (D.R.rS + 1), Gpt (D.mem u).A.T (D.mem u').A.T w' ≠ 0 → kind w' = kind w →
  ∀ Z : PairVal.MatR D, AtMat w' Z →
    (frPart γ Z).Finite ∧
    HasSum (fun γ' : {γ' : TermDef.Term D u u' F0 what₂ //
        (Corank.TermScal D γ γ' ∧ EligAt γ' w') ∧ locT M δ γ' = tupZ M δ u u' Z} =>
        ((PairVal.orbT D u u' F0 what₂ γ'.1 (zT γ'.1)).ncard : ℂ))
      ((frPart γ Z).ncard : ℂ)
def FrCount : Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w →
  ∀ w' : Point D.host.E (D.R.rS + 1), Gpt (D.mem u).A.T (D.mem u').A.T w' ≠ 0 → kind w' = kind w →
  ∀ Z : PairVal.MatR D, AtMat w' Z →
    ((frPart γ Z).ncard : ℂ) = ∏ᶠ p, kL M δ (D.mem u).A.T (D.mem u').A.T p w' (thT M δ γ p) (tupZ M δ u u' Z p)
end Steps
section IntMat
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {Mp : Loc.Model F E} {n : ℕ}
end IntMat
section Orb
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
end Orb
section Tri
variable {K : Type*} [CommRing K] {n : ℕ}
end Tri
section Local
variable {D : Formalism.BasicNotions.D7}
end Local
section LocalOrb
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
end LocalOrb
section TermRestr
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end TermRestr
section TauInv
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] (M : Loc.Model F E) {m : ℕ}
def matLR (Y : M.Mat m) (l ρ : Matrix (Fin m) (Fin m) M.R) (hl : IsUnit l.det) (hρ : IsUnit ρ.det) : M.Mat m :=
  ⟨l * Y.Z * ρ, by
    have e1 : ((l * Y.Z * ρ).map M.R.subtype).det = M.R.subtype l.det * (Y.Z.map M.R.subtype).det *
        M.R.subtype ρ.det := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.det_mul, Matrix.det_mul, RingHom.map_det, RingHom.map_det]
      rfl
    rw [e1]
    exact ((hl.map _).mul Y.unit).mul (hρ.map _)⟩
theorem range_matLR (Y : M.Mat m) (l ρ : Matrix (Fin m) (Fin m) M.R) (hl : IsUnit l.det) (hρ : IsUnit ρ.det) :
    LinearMap.range (matLR M Y l ρ hl hρ).Z.mulVecLin = (LinearMap.range Y.Z.mulVecLin).map l.mulVecLin := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨Y.Z.mulVec (ρ.mulVec y), ⟨_, rfl⟩, ?_⟩
    simp only [matLR, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨ρ⁻¹.mulVec y, ?_⟩
    simp only [matLR, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hρ, Matrix.mul_one]
def cokLR (Y : M.Mat m) (l ρ : Matrix (Fin m) (Fin m) M.R) (hl : IsUnit l.det) (hρ : IsUnit ρ.det) :
    M.Cok Y ≃ₗ[M.R] M.Cok (matLR M Y l ρ hl hρ) :=
  Submodule.Quotient.equiv _ _ (Matrix.toLinearEquiv' l (Matrix.invertibleOfIsUnitDet l hl)) (by
    rw [range_matLR]; rfl)
theorem cokLR_mk (Y : M.Mat m) (l ρ : Matrix (Fin m) (Fin m) M.R) (hl : IsUnit l.det) (hρ : IsUnit ρ.det)
    (x : Fin m → M.R) :
    cokLR M Y l ρ hl hρ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (l.mulVec x) := rfl
theorem unit_map {l : Matrix (Fin m) (Fin m) M.R} (hl : IsUnit l.det) : IsUnit (l.map M.R.subtype).det := by
  have : (l.map M.R.subtype).det = M.R.subtype l.det := by rw [RingHom.map_det]; rfl
  rw [this]; exact hl.map _
def isoLR (Y : M.Mat (m + 1)) (l ρ : Matrix (Fin (m + 1)) (Fin (m + 1)) M.R) (hl : IsUnit l.det) (hρ : IsUnit ρ.det)
    (hle : l.mulVec (Pi.single (Fin.last m) 1) = Pi.single (Fin.last m) 1)
    (hρe : ∀ b, (ρ.map M.R.subtype)⁻¹ (Fin.last m) b = if b = Fin.last m then 1 else 0) :
    M.Iso Y (matLR M Y l ρ hl hρ) :=
  ⟨cokLR M Y l ρ hl hρ, by
    show cokLR M Y l ρ hl hρ (Submodule.Quotient.mk _) = Submodule.Quotient.mk _
    rw [cokLR_mk, hle], by
    intro v
    induction v using Submodule.Quotient.induction_on with
    | H x =>
      rw [cokLR_mk]
      simp only [Loc.Model.lam, Submodule.liftQ_apply, Loc.Model.lamRaw, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, LinearMap.proj_apply]
      congr 1
      have hxl : (LinearMap.compLeft (Algebra.linearMap M.R E) (Fin (m + 1))) (l.mulVec x) =
          (l.map M.R.subtype).mulVec ((LinearMap.compLeft (Algebra.linearMap M.R E) (Fin (m + 1))) x) := by
        funext i
        simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply]
        exact RingHom.map_mulVec M.R.subtype l x i
      rw [hxl]
      have hm : ((matLR M Y l ρ hl hρ).Z.map M.R.subtype) =
          l.map M.R.subtype * Y.Z.map M.R.subtype * ρ.map M.R.subtype := by
        simp only [matLR, Matrix.map_mul]
      rw [hm, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (unit_map M hl), Matrix.mul_one, ← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last m)]
      · rw [hρe, if_pos rfl, one_mul]
      · intro b _ hb; rw [hρe, if_neg hb, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h⟩
end TauInv
section FrCut
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def repF (γ : TermDef.Term D u u' F0 what₂) : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E) :=
  match nrep γ with
  | some x => x.2.1
  | none => (Quot.out γ.cls).1
def tLoc (p : PlF D) (γ : TermDef.Term D u u' F0 what₂) : Loc.Term (Vp D p) (Zd.M p) D.R.rS :=
  locTerm Zd p γ.lam (lf D F0) (repF γ) (Tu D u) (Tu D u')
def locF' (p : PlF D) {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T') : Fin (D.R.rS + 1) → Vp D p :=
  fun b => (TermLoc.sgnP' D p b * frFac Zd.δ p b) • baseChange₂ D p (frame F' b)
def locSet (p : PlF D) (t₁ : Loc.Term (Vp D p) (Zd.M p) D.R.rS) (f₂' : Fin (D.R.rS + 1) → Vp D p)
    (φ : (locH Zd p).Wb t₁.f ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb t₁.f)
    (φ' : (locH Zd p).Wb t₁.f' ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb f₂') : Set (Submodule (Zd.M p).L.O (Vp D p)) :=
  {Λ₂ | (locH Zd p).IsGeneric ⟨Λ₂, t₁.f, f₂', t₁.T, t₁.T'⟩ ∧
    (locH Zd p).Respects t₁ ⟨Λ₂, t₁.f, f₂', t₁.T, t₁.T'⟩ φ φ'}
variable (u u' F0 what₂)
def FrGlob : Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w →
  ∀ w' : Point D.host.E (D.R.rS + 1), Gpt (D.mem u).A.T (D.mem u').A.T w' ≠ 0 → kind w' = kind w →
  ∀ Z : PairVal.MatR D, AtMat w' Z →
  ∃ (F'₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (φ : ∀ p, (locH Zd p).Wb (tLoc Zd p γ).f ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb (tLoc Zd p γ).f)
    (φ' : ∀ p, (locH Zd p).Wb (tLoc Zd p γ).f' ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb (locF' Zd p F'₂)),
    ZhatL (lf D F0) F'₂ = Z ∧
    (∀ p, LsDatumA.LocalCountHypotheses (locH Zd p) (tLoc Zd p γ) (tLoc Zd p γ).f (locF' Zd p F'₂) (φ p) (φ' p)) ∧
    (frPart γ Z).ncard = ∏ᶠ p, Nat.card (locSet Zd p (tLoc Zd p γ) (locF' Zd p F'₂) (φ p) (φ' p))
def FrLoc : Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w →
  ∀ w' : Point D.host.E (D.R.rS + 1), Gpt (D.mem u).A.T (D.mem u').A.T w' ≠ 0 → kind w' = kind w →
  ∀ Z : PairVal.MatR D, AtMat w' Z →
  ∀ (F'₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (p : PlF D)
    (φ : (locH Zd p).Wb (tLoc Zd p γ).f ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb (tLoc Zd p γ).f)
    (φ' : (locH Zd p).Wb (tLoc Zd p γ).f' ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb (locF' Zd p F'₂)),
    ZhatL (lf D F0) F'₂ = Z →
    LsDatumA.LocalCountHypotheses (locH Zd p) (tLoc Zd p γ) (tLoc Zd p γ).f (locF' Zd p F'₂) φ φ' →
    (Nat.card (locSet Zd p (tLoc Zd p γ) (locF' Zd p F'₂) φ φ') : ℂ) =
      kL Zd.M Zd.δ (D.mem u).A.T (D.mem u').A.T p w' (thT Zd.M Zd.δ γ p) (tupZ Zd.M Zd.δ u u' Z p)
variable {u u' F0 what₂}
end FrCut
section RestrFinal
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂) in

def EligRel : Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w → γ.relevant
end RestrFinal
section SgnLoc
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
end SgnLoc
section OrbAlg
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
def cornE (p : PlF D) (s : (D.s.atP p).Ep) : MatP D p :=
  Matrix.of fun a b => if a = Fin.last D.R.rS ∧ b = Fin.last D.R.rS then s else 0
end OrbAlg
section ClsOrb
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
def toR {p : PlF D} (l : MatP D p) (h : ∀ a b, l a b ∈ (M p).R) : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (M p).R :=
  Matrix.of fun a b => ⟨l a b, h a b⟩
end ClsOrb
section FrLocCut
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
def IntGenP : Prop :=
  ∀ (p : PlF D) (t : Loc.Term (Vp D p) (Zd.M p) D.R.rS), (locH Zd p).IsGeneric t →
    ∀ a b, (locH Zd p).ZZplus t a b ∈ (Zd.M p).R
variable (u u' : D.what₂.Word)
def InOrbZ : Prop :=
  ∀ (w : Point D.host.E (D.R.rS + 1)) (Z : PairVal.MatR D), AtMat w Z → ∀ p,
    InOrbP Zd.δ (D.mem u).A.T (D.mem u').A.T p w (CntLocal.ZZP (M := Zd.M) Zd.δ u u' p Z * LsDatumB.sgnP p)
variable (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
def Tau1 : Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w → ∀ p,
    thT Zd.M Zd.δ γ p = clsOf (Zd.M p) ((locH Zd p).ZZplus (tLoc Zd p γ) +
      cornE p (cornerSh Zd.δ (D.mem u).A.T (D.mem u').A.T p w))
def PartnerIsomorphismCount : Prop :=
  ∀ (p : PlF D) (T T' : ℕ) (w w' : Point D.host.E (D.R.rS + 1)) (t₁ : Loc.Term (Vp D p) (Zd.M p) D.R.rS)
    (f₂' : Fin (D.R.rS + 1) → Vp D p)
    (φ : (locH Zd p).Wb t₁.f ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb t₁.f)
    (φ' : (locH Zd p).Wb t₁.f' ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb f₂'),
    kind w = kind w' → t₁.T = ((T : ℕ) : (D.s.atP p).Fp) → t₁.T' = ((T' : ℕ) : (D.s.atP p).Fp) →
    LsDatumA.LocalCountHypotheses (locH Zd p) t₁ t₁.f f₂' φ φ' →
    (∃ uL uU : MatP D p, (∀ a, uL a a = 1 ∧ uU a a = 1) ∧ (∀ a b, a < b → uL a b = 0 ∧ uU b a = 0) ∧
      (locH Zd p).ZZplus t₁ = uL * modMat Zd.δ T T' p w * uU) →
    (∃ uL uU : MatP D p, (∀ a, uL a a = 1 ∧ uU a a = 1) ∧ (∀ a b, a < b → uL a b = 0 ∧ uU b a = 0) ∧
      Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T' = uL * modMat Zd.δ T T' p w' * uU) →
    (∀ a b, Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T' a b ∈ (Zd.M p).R) →
    Nat.card (locSet Zd p t₁ f₂' φ φ') =
      nIsoO Zd.M p (clsOf (Zd.M p) ((locH Zd p).ZZplus t₁ + cornE p (cornerSh Zd.δ T T' p w)))
        (clsOf (Zd.M p) (Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T' +
          cornE p (cornerSh Zd.δ T T' p w')))
end FrLocCut
section FrLocPf
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end FrLocPf
section Assembly
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end Assembly
end Formalism.L2.SG.Pf.PCount
namespace Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf


