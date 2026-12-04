-- Prove2me | Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:46:23.813735+00:00
-- url     : https://prove2.me/theorems/8eb43ce0-6093-53ec-9348-895f9d880b69
-- title:
--   Sat Gram Act L
-- statement:
--   Definitions and structural lemmas for Sat Gram Act L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActL.lean

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_33.hex_f5.Thm_Formalism_L2_SG_Pf_SatGramActL_nlam_conj
import Theorems.hex_d6.hex_f8.Thm_Formalism_L2_SG_Pf_nlam_conj
import Theorems.hex_0e.hex_da.Thm_Formalism_L2_SG_Saturated_pd_act
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_4d.hex_e0.Thm_P2M_Formalism_L2_SG_Saturated_inv_mem_AutF__eb0c017b3b5e
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
namespace Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Act
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
theorem mapLF_mul_act {Λ : Submodule (𝓞 D.host.E) (VS D).V} {β γ : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hβ : β ∈ Saturated.AutF Λ (lf D F0)) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) {T : D.host.E}
    (F : LFlag (VS D) D.R.rS T) :
    mapLF (β * γ) F = Saturated.act (⟨β, hβ⟩ : Saturated.AutF Λ (lf D F0)) (mapLF γ F) := by
  have hβi : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := (Saturated.mem_AutF.1 hβ).1.1
  have hβγ : β * γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := (Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem hβi hγ
  have ext : ∀ {G H : LFlag (VS D) D.R.rS T}, G.fl.e = H.fl.e → G.fl.z = H.fl.z → G.zt = H.zt → G = H := by
    rintro ⟨⟨e, z, _, _, _, _⟩, zt⟩ ⟨⟨e', z', _, _, _, _⟩, zt'⟩ he hz hzt
    dsimp only at he hz hzt
    subst he hz hzt
    rfl
  have h1 : mapLF (β * γ) F = ⟨mapFlag (β * γ) hβγ F.fl, (β * γ) F.zt⟩ := by
    simp only [mapLF, dif_pos hβγ]
  have h2 : mapLF γ F = ⟨mapFlag γ hγ F.fl, γ F.zt⟩ := by
    simp only [mapLF, dif_pos hγ]
  rw [h1, h2]
  exact ext rfl rfl rfl
variable (F0 F0') in

def actC (hPD : Saturated.PDIso D) {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} (x0 : X.B.I.GA)
    (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hx : RatLink X x0 β) (hβ : β ∈ Saturated.AutF Λ (lf D F0))
    (p : GCar X u u' F0 F0' Λ Λ') : GCar X u u' F0 F0' Λ Λ' :=
  ⟨(x0 * p.1.1, β * p.1.2), Formalism.L2.SG.Pf.ratLink_mul X hx p.2.1,
    (Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem (Saturated.mem_AutF.1 hβ).1.1 p.2.2.1,
    by rw [Formalism.L2.SG.Pf.gmap_mul, p.2.2.2.1]; exact (Saturated.mem_AutF.1 hβ).1.2,
    by rw [mapLF_mul_act hβ p.2.2.1]; exact Saturated.pd_act hPD ⟨β, hβ⟩ p.2.2.2.2⟩
theorem grel_actC (hPD : Saturated.PDIso D) {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} (x0 : X.B.I.GA)
    (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hx : RatLink X x0 β) (hβ : β ∈ Saturated.AutF Λ (lf D F0))
    {p q : GCar X u u' F0 F0' Λ Λ'} (h : GRel X u u' F0 F0' Λ Λ' p q) :
    GRel X u u' F0 F0' Λ Λ' (actC F0 F0' hPD x0 β hx hβ p) (actC F0 F0' hPD x0 β hx hβ q) := by
  unfold GRel at h ⊢
  obtain ⟨n, hn, n', hn', hq⟩ := h
  refine ⟨β * n * β⁻¹, nlam_conj hβ hn, n', hn', ?_⟩
  show β * q.1.2 = β * n * β⁻¹ * (β * p.1.2) * n'
  rw [hq]
  simp only [mul_assoc, inv_mul_cancel_left]
variable (F0 F0') in

def actQ (hPD : Saturated.PDIso D) {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} (x0 : X.B.I.GA)
    (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hx : RatLink X x0 β) (hβ : β ∈ Saturated.AutF Λ (lf D F0)) :
    GQ X u u' F0 F0' Λ Λ' → GQ X u u' F0 F0' Λ Λ' :=
  Quot.map (actC F0 F0' hPD x0 β hx hβ) (fun _ _ h => grel_actC hPD x0 β hx hβ h)
theorem actQ_mk (hPD : Saturated.PDIso D) {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} (x0 : X.B.I.GA)
    (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hx : RatLink X x0 β) (hβ : β ∈ Saturated.AutF Λ (lf D F0))
    (p : GCar X u u' F0 F0' Λ Λ') :
    actQ F0 F0' hPD x0 β hx hβ (Quot.mk _ p) = Quot.mk _ (actC F0 F0' hPD x0 β hx hβ p) := rfl
theorem actQ_comp (hPD : Saturated.PDIso D) {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} (x0 x1 : X.B.I.GA)
    (β β1 : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hx : RatLink X x0 β) (hx1 : RatLink X x1 β1)
    (hβ : β ∈ Saturated.AutF Λ (lf D F0)) (hβ1 : β1 ∈ Saturated.AutF Λ (lf D F0))
    (e1 : x1 * x0 = 1) (e2 : β1 * β = 1) (c : GQ X u u' F0 F0' Λ Λ') :
    actQ F0 F0' hPD x1 β1 hx1 hβ1 (actQ F0 F0' hPD x0 β hx hβ c) = c := by
  induction c using Quot.ind with
  | mk p =>
    rw [actQ_mk, actQ_mk]
    congr 1
    apply Subtype.ext
    show (x1 * (x0 * p.1.1), β1 * (β * p.1.2)) = p.1
    rw [← mul_assoc, ← mul_assoc, e1, e2, one_mul, one_mul]
variable (what₂ rows') in

def phiT (hPD : Saturated.PDIso D) (x0 : X.B.I.GA) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hx : RatLink X x0 β)
    (t : GTerm X u u' F0 F0' what₂ rows') : GTerm X u u' F0 F0' what₂ rows' :=
  if h : β ∈ Saturated.AutF t.lam (lf D F0) then
    ⟨t.lam, t.mem, t.lam', t.mem', actQ F0 F0' hPD x0 β hx h t.cls⟩ else t
theorem phiT_pos (hPD : Saturated.PDIso D) (x0 : X.B.I.GA) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hx : RatLink X x0 β) (t : GTerm X u u' F0 F0' what₂ rows') (h : β ∈ Saturated.AutF t.lam (lf D F0)) :
    phiT what₂ rows' hPD x0 β hx t = ⟨t.lam, t.mem, t.lam', t.mem', actQ F0 F0' hPD x0 β hx h t.cls⟩ := by
  simp only [phiT, dif_pos h]
theorem autF_inv_iff {Λ : Submodule (𝓞 D.host.E) (VS D).V} {β : (VS D).V ≃ₗ[D.host.E] (VS D).V} :
    β⁻¹ ∈ Saturated.AutF Λ (lf D F0) ↔ β ∈ Saturated.AutF Λ (lf D F0) := ⟨fun h => by simpa using Saturated.inv_mem_AutF' h, Saturated.inv_mem_AutF'⟩
theorem phiT_comp (hPD : Saturated.PDIso D) (x0 x1 : X.B.I.GA) (β β1 : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hx : RatLink X x0 β) (hx1 : RatLink X x1 β1) (e1 : x1 * x0 = 1) (e2 : β1 * β = 1)
    (t : GTerm X u u' F0 F0' what₂ rows') :
    phiT what₂ rows' hPD x1 β1 hx1 (phiT what₂ rows' hPD x0 β hx t) = t := by
  have hb1 : β1 = β⁻¹ := eq_inv_of_mul_eq_one_left e2
  by_cases h : β ∈ Saturated.AutF t.lam (lf D F0)
  · have h1 : β1 ∈ Saturated.AutF t.lam (lf D F0) := by
      rw [hb1]; exact Saturated.inv_mem_AutF' h
    rw [phiT_pos hPD x0 β hx t h]
    rw [phiT_pos hPD x1 β1 hx1 (⟨t.lam, t.mem, t.lam', t.mem', actQ F0 F0' hPD x0 β hx h t.cls⟩ :
      GTerm X u u' F0 F0' what₂ rows') h1]
    rw [actQ_comp hPD x0 x1 β β1 hx hx1 h h1 e1 e2]
  · have h1 : β1 ∉ Saturated.AutF t.lam (lf D F0) := by
      rw [hb1, autF_inv_iff]; exact h
    simp only [phiT, dif_neg h, dif_neg h1]
variable (what₂ rows') in

def phiE (hPD : Saturated.PDIso D) (x0 : X.B.I.GA) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hx : RatLink X x0 β) :
    GTerm X u u' F0 F0' what₂ rows' ≃ GTerm X u u' F0 F0' what₂ rows' where
  toFun := phiT what₂ rows' hPD x0 β hx
  invFun := phiT what₂ rows' hPD x0⁻¹ β⁻¹ (Formalism.L2.SG.Pf.ratLink_inv X hx)
  left_inv t := phiT_comp hPD x0 x0⁻¹ β β⁻¹ hx _ (inv_mul_cancel x0) (inv_mul_cancel β) t
  right_inv t := phiT_comp hPD x0⁻¹ x0 β⁻¹ β _ hx (mul_inv_cancel x0) (mul_inv_cancel β) t
end Act
section FC
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
end FC
section SM
open Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {Λ : Submodule (𝓞 E) S.V}
  {r : ℕ} {T T' : E} {F : LFlag S r T}
variable {P : LFlag S r T' → Prop}
end SM
section SMC
open Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
end SMC
section BL
open Matrix
variable {D : D7} (X : HidaSetting D)
theorem crd_inj {y y' : (VS D).V} (h : X.crd y = X.crd y') : y = y' := by
  apply X.bas.repr.injective
  ext i
  have hi := congrArg X.ιE (congrFun h i)
  simpa only [HidaSetting.crd, crdOf, RingEquiv.apply_symm_apply] using hi
def linM (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) : (VS D).V →ₗ[D.host.E] (VS D).V :=
  Matrix.toLin X.bas X.bas (M.map X.ιE)
theorem crd_linM (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) (y : (VS D).V) :
    X.crd (linM X M y) = M *ᵥ X.crd y := by
  funext i
  have h := LinearMap.toMatrix_mulVec_repr X.bas X.bas (linM X M) y
  simp only [linM, LinearMap.toMatrix_toLin] at h
  simp only [HidaSetting.crd, crdOf, linM]
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, RingEquiv.symm_apply_apply]
  rfl
def linGL (M : GL (Fin X.B.I.n) X.B.I.E) : (VS D).V ≃ₗ[D.host.E] (VS D).V :=
  LinearEquiv.ofLinear (linM X (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E))
    (linM X ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E))
    (LinearMap.ext fun y => crd_inj X (by
      rw [LinearMap.comp_apply, crd_linM, crd_linM, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.one_mulVec]; rfl))
    (LinearMap.ext fun y => crd_inj X (by
      rw [LinearMap.comp_apply, crd_linM, crd_linM, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mulVec]; rfl))
end BL
section HS
variable {D : D7} {X : HidaSetting D}
def piUe (w : D.what₂.Word) (s : X.B.I.Ginf) (hs : s ∈ Hinf X w) : X.Vpi w ≃ₗᵢ[ℂ] X.Vpi w :=
  have hsS : s ∈ X.SinfU w := hinf_le_sinf X w s hs
  have hsS' : s⁻¹ ∈ X.SinfU w := hinf_le_sinf X w s⁻¹ ((Hinf X w).inv_mem hs)
  have e1 : X.piU w s * X.piU w s⁻¹ = 1 := by
    rw [← (X.piU_rep w).2.1 _ hsS _ hsS', mul_inv_cancel, (X.piU_rep w).1]
  have e2 : X.piU w s⁻¹ * X.piU w s = 1 := by
    rw [← (X.piU_rep w).2.1 _ hsS' _ hsS, inv_mul_cancel, (X.piU_rep w).1]
  { toLinearEquiv := LinearEquiv.ofLinearMap (X.piU w s).toLinearMap (X.piU w s⁻¹).toLinearMap
      (LinearMap.ext fun v => by
        have := congrArg (fun A : X.Vpi w →L[ℂ] X.Vpi w => A v) e1
        simpa using this)
      (LinearMap.ext fun v => by
        have := congrArg (fun A : X.Vpi w →L[ℂ] X.Vpi w => A v) e2
        simpa using this)
    norm_map' := (LinearMap.isometryOfInner (X.piU w s).toLinearMap
      (fun x y => (X.piU_rep w).2.2.1 s hsS x y)).norm_map }
end HS
section HSc
variable {Wq Wp : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
def hsL (P : Wp ≃ₗᵢ[ℂ] Wp) : Formalism.L2.SG.PackageTie.HS Wq Wp ≃ₗᵢ[ℂ] Formalism.L2.SG.PackageTie.HS Wq Wp :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => P)
end HSc
section OOL
variable {D : D7} (X : HidaSetting D)
end OOL
section Main
open Formalism.L2.SG.Pf.SatGramRep
end Main
end Formalism.L2.SG.Pf.SatGramActL


