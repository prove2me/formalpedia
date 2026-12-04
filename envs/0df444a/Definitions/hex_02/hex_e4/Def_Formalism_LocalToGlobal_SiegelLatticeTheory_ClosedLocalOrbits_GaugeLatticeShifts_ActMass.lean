-- Prove2me | Definitions.hex_02.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMass
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:55:52.803431+00:00
-- url     : https://prove2.me/theorems/02e49f40-eb55-51ec-835f-be4191a42c3b
-- title:
--   Act Mass
-- statement:
--   Definitions and structural lemmas for Act Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ActMass.lean

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_95.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormClosed
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_59.hex_43.Thm_Formalism_L2_SG_Pf_LatDictK_fmatK_mul
import Theorems.hex_8f.hex_22.Thm_Formalism_L2_SG_Pf_LatDict_kset_iff
import Theorems.hex_72.hex_23.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_kset_iff
import Theorems.hex_98.hex_fe.Thm_Formalism_L2_SG_Pf_gamIsom_of
import Theorems.hex_9d.hex_93.Thm_Formalism_L2_SG_Pf_inclInj_holds
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_07.hex_47.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_gmap_iff
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.NormCut
namespace Formalism.L2.SG.Pf.Act
section Mass
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word}
theorem map_X_eq_of_mem_stabF {β : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hβ : β ∈ stabF D (X.Fu u)) :
    (X.Fu u).X.map (β : (VS D).V →ₗ[D.host.E] (VS D).V) = (X.Fu u).X := by
  have hX : (X.Fu u).X = (X.Fu u).Xa D.R.rS := by
    unfold Formalism.MainNotions.S.FlagG.X Formalism.MainNotions.S.FlagG.Xa
    congr 1
    ext v
    simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  rw [hX]
  exact hβ.2.1 D.R.rS
theorem stab_perpS {β : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hβ : β ∈ stabF D (X.Fu u)) {x : (VS D).V}
    (hx : x ∈ perpS (VS D) (X.Fu u).X) : β x ∈ perpS (VS D) (X.Fu u).X := by
  intro w hw
  have hw' : w ∈ (X.Fu u).X.map (β : (VS D).V →ₗ[D.host.E] (VS D).V) := by
    rw [map_X_eq_of_mem_stabF hβ]
    exact hw
  obtain ⟨w', hw'X, rfl⟩ := hw'
  exact (hβ.1 w' x).trans (hx w' hw'X)
theorem stab_X {β : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hβ : β ∈ stabF D (X.Fu u)) {x : (VS D).V}
    (hx : x ∈ (X.Fu u).X) : β x ∈ (X.Fu u).X := by
  rw [← map_X_eq_of_mem_stabF hβ]
  exact Submodule.mem_map_of_mem hx
def indW (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hβ : β ∈ stabF D (X.Fu u)) :
    WbQ D (X.Fu u) →ₗ[D.host.E] WbQ D (X.Fu u) :=
  Submodule.mapQ _ _ ((β : (VS D).V →ₗ[D.host.E] (VS D).V).restrict (fun x hx => stab_perpS hβ hx))
    (fun x hx => stab_X hβ hx)
theorem indW_mem (Λ : Submodule (𝓞 D.host.E) (VS D).V) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hβ : β ∈ stabF D (X.Fu u)) (hΛ : Formalism.HermitianLatticesTheory.gmap β Λ = Λ) :
    (indW β hβ : WbQ D (X.Fu u) → WbQ D (X.Fu u)) ∈ autLz D (X.Fu u) Λ :=
  ⟨β, hβ, hΛ, by intros; rfl⟩
variable {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (cs : ColSys X u what₂)
def GamL (q : {Λ // Λ ∈ what₂}) : Type :=
  {g : Gam X u // colD (cs.h (cs.base q.1)) (iotaF X u g * cs.h (cs.base q.1)) ∈ X.B.I.Kset}
theorem aK_eq (hb : Hfin X u) (γ : Gam X u) :
    ((hb : X.B.I.Gf) * X.xu u)⁻¹ * (iotaF X u γ : X.B.I.Gf) * ((hb : X.B.I.Gf) * X.xu u) =
      colD hb (iotaF X u γ * hb) := by
  first
    | rfl
    | (simp only [colD, Subgroup.coe_mul]; group)
    | (simp only [colD, Subgroup.coe_mul, Submonoid.coe_mul]; group)
    | (unfold colD; group)
    | (simp [colD, mul_assoc])
def gamL_levi (TR : TypedRed X) (q : {Λ // Λ ∈ what₂}) (g : GamL cs q) : Aset TR cs q :=
  ⟨levi TR (colD (cs.h (cs.base q.1)) (iotaF X u g.1 * cs.h (cs.base q.1))),
    g.1, by rw [aK_eq]; exact g.2, by rw [aK_eq]⟩
end Mass
end Formalism.L2.SG.Pf.Act
namespace Formalism.L2.SG.Pf.Act
section Mass2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict Formalism.L2.SG.Pf.LatDictK
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word}
def isoG (g : Gam X u) : (VS D).V ≃ₗ[D.host.E] (VS D).V := (gamIsom_of X (inclInj_holds X) u g).choose
theorem isoG_stab (g : Gam X u) : isoG g ∈ stabF D (X.Fu u) := (gamIsom_of X (inclInj_holds X) u g).choose_spec.1
theorem isoG_spec (g : Gam X u) (y : (VS D).V) :
    incl X.B.I (X.crd (isoG g y)) = X.B.I.fmat (g : X.B.I.GA).2 *ᵥ incl X.B.I (X.crd y) := by
  first
    | exact (gamIsom_of X (inclInj_holds X) u g).choose_spec.2 y
    | exact (gamIsom_of X (inclInj_holds X) u g).choose_spec.2.1 y
    | exact ((gamIsom_of X (inclInj_holds X) u g).choose_spec.2 y).1
    | exact (gamIsom_of X (inclInj_holds X) u g).choose_spec.2.1 y
variable {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (cs : ColSys X u what₂)
theorem lam_iff (q : {Λ // Λ ∈ what₂}) (y : (VS D).V) :
    y ∈ q.1 ↔ X.B.I.fmat (((cs.h (cs.base q.1) : X.B.I.Gf) * X.xu u)⁻¹) *ᵥ incl X.B.I (X.crd y) ∈ X.B.I.Lf := by
  have := cs.lat_eq (cs.base q.1) y
  rwa [cs.base_lam q.1 q.2] at this
theorem isoG_lat (q : {Λ // Λ ∈ what₂}) (g : GamL cs q) : Formalism.HermitianLatticesTheory.gmap (isoG g.1) q.1 = q.1 := by
  set hb := cs.h (cs.base q.1)
  have hκ := g.2
  set κ := colD hb (iotaF X u g.1 * hb) with hκdef
  have hcomm : ((hb : X.B.I.Gf) * X.xu u)⁻¹ * (g.1 : X.B.I.GA).2 = κ * ((hb : X.B.I.Gf) * X.xu u)⁻¹ := by
    rw [hκdef]; unfold colD
    show _ = (((hb : X.B.I.Gf) * X.xu u)⁻¹ * (((iotaF X u g.1 : Hfin X u) : X.B.I.Gf) * hb * X.xu u)) * _
    show _ = (((hb : X.B.I.Gf) * X.xu u)⁻¹ * ((g.1 : X.B.I.GA).2 * hb * X.xu u)) * _
    group
  have key : ∀ y, isoG g.1 y ∈ q.1 ↔ y ∈ q.1 := by
    intro y
    rw [lam_iff, lam_iff, isoG_spec, mulVec_mulVec]
    have e : X.B.I.fmat (((hb : X.B.I.Gf) * X.xu u)⁻¹) * X.B.I.fmat (g.1 : X.B.I.GA).2 =
        X.B.I.fmat κ * X.B.I.fmat (((hb : X.B.I.Gf) * X.xu u)⁻¹) := by
      rw [← fmatK_mul, ← fmatK_mul, hcomm]
    rw [e, ← mulVec_mulVec]
    have := kset_iff X (K_inv X.B.I hκ) (X.B.I.fmat (((hb : X.B.I.Gf) * X.xu u)⁻¹) *ᵥ incl X.B.I (X.crd y))
    rwa [inv_inv] at this
  ext x
  rw [Formalism.L2.SG.Saturated.mem_gmap_iff]
  constructor
  · intro h; have := (key _).2 h; rwa [LinearEquiv.apply_symm_apply] at this
  · intro h; exact (key _).1 (by rwa [LinearEquiv.apply_symm_apply])
def gamL_autLz (q : {Λ // Λ ∈ what₂}) (g : GamL cs q) : autLz D (X.Fu u) q.1 :=
  ⟨indW (isoG g.1) (isoG_stab g.1), indW_mem q.1 _ _ (isoG_lat cs q g)⟩
end Mass2
end Formalism.L2.SG.Pf.Act
namespace Formalism.L2.SG.Pf
end Formalism.L2.SG.Pf


