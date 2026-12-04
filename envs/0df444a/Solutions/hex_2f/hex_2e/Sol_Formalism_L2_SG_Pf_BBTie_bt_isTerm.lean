-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_isTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:14:53.241827+00:00
-- url     : https://prove2.me/submissions/e2330836-ec98-4b98-a2c0-cbd3c7496d23

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_77.hex_89.Thm_Formalism_L2_SG_Pf_BBTie_bt_frameAct_one
import Theorems.hex_0c.hex_b4.Thm_P2M_Formalism_L2_SG_Pf_BBTie_sgnP_last__98ba2473a8c2
import Theorems.hex_8c.hex_1b.Thm_P2M_Formalism_L2_SG_Pf_BBTie_bt_sgnP__last_ef0a8cde550d
import Theorems.hex_ea.hex_b8.Thm_Formalism_L2_SG_Pf_BBTie_local_discriminant_is_unit
import Theorems.hex_aa.hex_a8.Thm_Formalism_L2_SG_Pf_BBTie_bt_Gdet_ne
import Theorems.hex_bd.hex_51.Thm_Formalism_L2_SG_Pf_BBTie_bt_selfDual
import Theorems.hex_48.hex_02.Thm_Formalism_L2_SG_Pf_BBTie_bt_isFrame
import Theorems.hex_ac.hex_63.Thm_Formalism_L2_SG_Pf_BBTie_bt_Tu_ne
import Theorems.hex_5f.hex_a9.Thm_Formalism_L2_SG_Pf_BBTie_bt_T_typed
import Theorems.hex_9f.hex_c7.Thm_Formalism_L2_SG_Pf_BBTie_bt_natF_unit
import Theorems.hex_25.hex_f4.Thm_Formalism_L2_SG_Pf_BBTie_bt_pair_li
import Theorems.hex_cc.hex_b2.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_second
import Theorems.hex_46.hex_fa.Thm_Formalism_L2_SG_Pf_BBTie_bt_q_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.S.locC_Fp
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
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hE : LocEqC D Z) (hS : LocSatC D Z) (hD : LocDiffC D Z) (hDu : LocUnimodC D Z) (p : PlF D)
    {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (hR : IsRowLat D F0 Λ) (hPD : PD D Λ (lf D F0) u' F') (hG : Gflag F0 F'.fl ≠ 0)
    (hD1 : Formalism.MainNotions.S.Dl F0 F'.fl (D.R.rS + 1) ≠ 0) :
    (locH Z p).IsTerm (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')) := by
  obtain ⟨h1, h2, -⟩ := bt_pair_li F0 F' hG
  have hFix := hR.2.1
  have hΛfg : Λ.FG := hFix.1.fg
  have hu := admissibility_witness_unitriangular Λ (lf D F0) F'
  have hf : (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f = fun a => (sgnP D p a * frFac Z.δ p a) •
      baseChange₂ D p (frameAct F0.fvec (1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E))⁻¹ a) := by
    funext a; rw [inv_one, bt_frameAct_one]; rfl
  have hF1 : (locH Z p).IsFrame (lattice₂ D Z.M p Λ) D.R.rS (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f
      ((Tu D u : ℕ) : (D.s.atP p).Fp) := by
    rw [hf]
    exact bt_isFrame Z hS hD p F0 Λ hΛfg hR.2.2 hFix.2.2.1.1 hFix.2.2.2.2 (sgnP D p) (localSign_sq p)
      (sgnP_last₂ p) 1 (fun a b h => Matrix.one_apply_ne (ne_of_lt h).symm) (fun a => Matrix.one_apply_eq a) h1
      (bt_Tu_ne u)
  have hF2 : (locH Z p).IsFrame (lattice₂ D Z.M p Λ) D.R.rS (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f'
      ((Tu D u' : ℕ) : (D.s.atP p).Fp) :=
    bt_isFrame Z hS hD p F'.fl Λ hΛfg hPD.2.2.2 hPD.1.1 hPD.2.2.1.2 (sgnP' D p) (sgnP'_sq p) (bt_sgnP'_last p) _
      hu.1 hu.2 h2 (bt_Tu_ne u')
  refine ⟨bt_selfDual Z hDu p Λ hFix.1 hFix.2.1, hF1, hF2, local_discriminant_is_unit Z p F0 Λ F' _ _ hD1,
    bt_Gdet_ne Z p F0 Λ F' hG, ?_⟩
  intro g hg
  have hagree := (Z.agree p).2.2.2.2.2
  obtain ⟨sg, hs, hgq⟩ : ∃ sg, (D.s.atP p).split = some sg ∧ g.q = sg.q := by
    rcases hs : (D.s.atP p).split with _ | sg
    · rw [hg, hs] at hagree; exact hagree.elim
    · rw [hg, hs] at hagree; exact ⟨sg, rfl, hagree.2⟩
  have hin : Loc.resChar p ∈ ({D.host.g 0, D.host.g 1} : Finset ℕ) := by rw [← D.s_split p, hs]; rfl
  obtain ⟨hTu, k, hk⟩ := bt_T_typed p hin u u'
  obtain ⟨hTu', -⟩ := bt_T_typed p hin u' u
  have hq : (g.q : (D.s.atP p).Fp) = (Loc.resChar p : (D.s.atP p).Fp) := by rw [hgq]; exact sg.q_eq
  refine ⟨⟨(bt_natF_unit p _ hTu).choose, (bt_natF_unit p _ hTu').choose, (bt_natF_unit p _ hTu).choose_spec,
    (bt_natF_unit p _ hTu').choose_spec⟩, ⟨(k : 𝒪[(D.s.atP p).Fp]), ?_⟩, ?_⟩
  · rw [hq]
    have := congrArg (fun z : ℤ => (z : (D.s.atP p).Fp)) hk
    push_cast at this
    show ((Tu D u : ℕ) : (D.s.atP p).Fp) - ((Tu D u' : ℕ) : (D.s.atP p).Fp) =
      (Loc.resChar p : (D.s.atP p).Fp) ^ 2 * ((k : 𝒪[(D.s.atP p).Fp]) : (D.s.atP p).Fp)
    simpa using this
  · intro b
    have hmem := bt_typed_second Z hE hD p F0 Λ F' hR hPD g hg b
    have e : (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f' b - (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f b =
        algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) •
        (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹) •
          ((locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f' b - (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f b)) := by
      rw [smul_smul, ← map_mul, mul_inv_cancel₀ (bt_q_ne Z p g), map_one, one_smul]
    rw [e]
    exact Submodule.subset_span ⟨_, hmem, rfl⟩
end Formalism.L2.SG.Pf.BBTie
