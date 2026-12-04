-- Prove2me | Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:55:11.196035+00:00
-- url     : https://prove2.me/theorems/0ab2285a-ee5d-503f-8b57-eb4b5b4ad8f9
-- title:
--   Not Isobaric Rigid
-- statement:
--   Definitions and structural lemmas for Not Isobaric Rigid, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotIsobaricRigid.lean

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_1c.Thm_GlobalTheory_WeilDeligne_WD_card_eig
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_WeilDeligne_WD_frobEig_char
import Theorems.hex_fb.hex_f9.Thm_GlobalTheory_WeilDeligne_WD_frobEig_lpSum
import Theorems.hex_df.hex_f6.Thm_GlobalTheory_WeilDeligne_WD_frobEig_ne_zero
import Theorems.hex_45.hex_04.Thm_GlobalTheory_WeilDeligne_WD_frobEig_tw
import Theorems.hex_25.hex_d6.Thm_GlobalTheory_WeilDeligne_WD_frobEig_zero
import Theorems.hex_a8.hex_52.Thm_GlobalTheory_WeilDeligne_WD_inePol_sum
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_WeilDeligne_WD_inePol_tw
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_15.hex_c2.Thm_GlobalTheory_WeilDeligne_WD_lpDim_char
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_a6.hex_b4.Thm_GlobalTheory_WeilDeligne_WD_lpDim_sum
import Theorems.hex_65.hex_96.Thm_GlobalTheory_WeilDeligne_WD_lpDim_tw
import Theorems.hex_9b.hex_fa.Thm_GlobalTheory_WeilDeligne_WD_lpDim_zero
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_9b.hex_d3.Thm_GlobalTheory_WeilDeligne_WD_lpSum_assoc
import Theorems.hex_45.hex_c4.Thm_GlobalTheory_WeilDeligne_WD_lpSum_comm
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_da.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_lpSum_zero
import Theorems.hex_37.hex_90.Thm_GlobalTheory_WeilDeligne_WD_lpTw_add
import Theorems.hex_05.hex_0c.Thm_GlobalTheory_WeilDeligne_WD_lpTw_sum
import Theorems.hex_6d.hex_87.Thm_GlobalTheory_WeilDeligne_WD_lpTw_zero
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_WeilDeligne_WD_lpUnr_spec
import Theorems.hex_83.hex_b6.Thm_GlobalTheory_WeilDeligne_WD_lpZero_unr
import Theorems.hex_00.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_monomial_char_iff
import Theorems.hex_bd.hex_0d.Thm_GlobalTheory_WeilDeligne_WD_monomial_sum_iff
import Theorems.hex_e5.hex_57.Thm_GlobalTheory_WeilDeligne_WD_monomial_twist_iff
import Theorems.hex_65.hex_06.Thm_GlobalTheory_WeilDeligne_WD_tempered_unr
import Theorems.hex_d7.hex_4c.Thm_GlobalTheory_WeilDeligne_WD_unr_eq_lpUnr
import Theorems.hex_c8.hex_cc.Thm_GlobalTheory_WeilDeligne_WD_unr_iff_ine
import Theorems.hex_ca.hex_c5.Thm_GlobalTheory_WeilDeligne_WD_unr_lpChar
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_cb.hex_3d.Thm_GlobalTheory_WeilDeligne_WD_unr_mono0
import Theorems.hex_42.hex_40.Thm_GlobalTheory_WeilDeligne_WD_unr_sum
import Theorems.hex_4e.hex_cd.Thm_GlobalTheory_WeilDeligne_WD_unr_tw
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
namespace GlobalTheory.RowTie.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
theorem sign_ne (ε : ℤˣ) : (0 : ℂ) ∉ ({((ε : ℤ) : ℂ)} : Multiset ℂ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
theorem sign_inv (ε : ℤˣ) : ((ε : ℤ) : ℂ)⁻¹ = ((ε : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
abbrev WDw (N : NData R H what₂) (w : PlE H) : Type := WD (E := H.E) (A := N.plOm.1 w) (w := w) (N.plOm.2 w)
def sg (N : NData R H what₂) (ε : ℤˣ) (w : PlE H) : WDw N w := WD.lpUnr _ {((ε : ℤ) : ℂ)}
theorem sg_spec (N : NData R H what₂) (ε : ℤˣ) (w : PlE H) :
    (sg N ε w).unr ∧ (sg N ε w).frobEig = {((ε : ℤ) : ℂ)} ∧ (sg N ε w).lpDim = 1 :=
  WD.lpUnr_spec _ (sign_ne ε)
theorem sg_mul (N : NData R H what₂) (ε δ : ℤˣ) (w : PlE H) :
    sg N (ε * δ) w = (sg N ε w).lpChar (sg N δ w) := by
  have hu := WD.unr_lpChar _ _ (sg_spec N ε w).1 (sg_spec N δ w).1
  rw [WD.unr_eq_lpUnr _ hu, WD.frobEig_char _ _ _ (sg_spec N ε w).1 (sg_spec N δ w).1 (sg_spec N δ w).2.1,
    (sg_spec N ε w).2.1]
  simp [sg]
set_option synthInstance.maxHeartbeats 400000 in

def wdAut (N : NData R H what₂) [IsEmpty N.Loc] (A₀ : NAut N)
    (τ : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ) (γ : Fin 2 → PlE H → G H.E N.Om) : NAut N where
  LP := WDw N
  lpDim := WD.lpDim
  lpZero := fun _ => WD.lpZero _
  lpSum := WD.lpSum
  lpTw := WD.lpTw
  lpChar := WD.lpChar
  lpUnr := fun _ m => WD.lpUnr _ m
  mono0 := WD.mono0
  unr := WD.unr
  frobEig := WD.frobEig
  tempered := WD.tempered
  inePol := WD.inePol
  items₂ := fun k w a => haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩; WD.lab (τ k) (γ k w) a
  lpDim_zero := fun _ => WD.lpDim_zero _
  lpDim_sum := WD.lpDim_sum
  lpDim_tw := WD.lpDim_tw
  lpUnr_spec := fun _ m hm => WD.lpUnr_spec m hm
  unr_sum := WD.unr_sum
  monomial_sum_iff := WD.monomial_sum_iff
  frobEig_sum := fun a b _ _ => WD.frobEig_lpSum a b
  unr_tw := WD.unr_tw
  monomial_twist_iff := WD.monomial_twist_iff
  frobEig_tw := WD.frobEig_tw
  frobEig_char := fun a χ c ha hχ _ => WD.frobEig_char a χ c ha hχ
  lpDim_char := WD.lpDim_char
  unr_char := fun a χ _ => WD.unr_lpChar a χ
  monomial_char_iff := WD.monomial_char_iff
  lpZero_unr := fun _ => WD.lpZero_unr
  frobEig_zero := fun _ => WD.frobEig_zero
  lpSum_zero := WD.lpSum_zero
  lpSum_comm := WD.lpSum_comm
  lpSum_assoc := WD.lpSum_assoc
  lpTw_zero := WD.lpTw_zero
  lpTw_add := WD.lpTw_add
  lpTw_sum := WD.lpTw_sum
  unr_eq_lpUnr := WD.unr_eq_lpUnr
  unr_mono0 := WD.unr_mono0
  frobEig_ne_zero := WD.frobEig_ne_zero
  frobEig_card := fun a _ => WD.card_eig a _
  tempered_unr := WD.tempered_unr
  inePol_sum := WD.inePol_sum
  inePol_tw := WD.inePol_tw
  unr_iff_ine := WD.unr_iff_ine
  inertiaCharpoly_zero := fun k w => haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩;
    WD.lab_of_lpDim_eq_zero _ _ (WD.lpDim_zero _)
  inertiaCharpoly_add := fun k w a b => haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩; WD.lab_lpSum _ _ a b
  CG := fun a => {_ε : ℤˣ // a = 1}
  csd := fun _ => True
  ralg := fun {a} _ => ∀ _τ : H.E →+* ℂ, ({0} : Multiset ℂ).Nodup ∧
    ∀ z ∈ ({0} : Multiset ℂ), ∃ n : ℤ, z = (n : ℂ) + ((a : ℂ) - 1) / 2
  locG := fun π w => sg N π.1 w
  locG_dim := fun π w => (sg_spec N π.1 w).2.2.trans π.2.symm
  locG_unr_ae := fun π => Filter.Eventually.of_forall fun w => (sg_spec N π.1 w).1
  tw := fun π χ => ⟨π.1 * χ.1, π.2⟩
  locG_tw := fun π χ w => sg_mul N _ _ w
  infG := fun _ _ => {0}
  infG_card := fun π _ => π.2.symm
  ralg_def := fun _ => Iff.rfl
  infG_tw := fun π χ τ s h => by
    have : (0 : ℂ) = s := Multiset.singleton_inj.1 h
    subst this; simp
  csd_tw := fun _ _ _ _ => trivial
  csd_unr := fun π w w' _ _ _ => ⟨(sg_spec N π.1 w').1, by
    rw [(sg_spec N π.1 w').2.1, (sg_spec N π.1 w).2.1, Multiset.map_singleton, sign_inv]⟩
  etaT := ⟨-1, rfl⟩
  etaTinv := ⟨-1, rfl⟩
  etaT_unr := fun w => (sg_spec N _ w).1
  etaT_inert := fun w _ => by rw [(sg_spec N _ w).2.1]; simp
  etaTinv_def := fun w => ⟨(sg_spec N _ w).1, by
    rw [(sg_spec N _ w).2.1, Multiset.map_singleton, sign_inv]⟩
  etaT_split := fun w w' _ _ a b ha hb => by
    rw [(sg_spec N _ _).2.1, Multiset.singleton_inj] at ha hb
    rw [← ha, ← hb]; simp
  plGw := A₀.plGw
  plGw_over := A₀.plGw_over
  plGw_inj := A₀.plGw_inj
  plGw_nconj := A₀.plGw_nconj
  iotaQ := fun i => isEmptyElim i
  iotaQC := fun i => isEmptyElim i
  iota_LL := fun i => isEmptyElim i
  iotaQ_alg := fun i => isEmptyElim i
  muC := fun i => isEmptyElim i
  muC_csd := fun i => isEmptyElim i
  AV := fun i => isEmptyElim i
  finAV := fun i => isEmptyElim i
  ptV := fun i => isEmptyElim i
  typeV := fun i => isEmptyElim i
  typeV_ne := fun i => isEmptyElim i
  typeV_indep := fun i => isEmptyElim i
  typeV_top := fun i => isEmptyElim i
  pt_surj := fun i => isEmptyElim i
  eig_dim := fun i => isEmptyElim i
  locV := fun i => isEmptyElim i
  satV := fun i => isEmptyElim i
  locV_unr := fun i => isEmptyElim i
  pt_loc := fun i => isEmptyElim i
  infWt := fun i => isEmptyElim i
  locW := fun i => isEmptyElim i
  satW := fun i => isEmptyElim i
  lab_loc := fun i => isEmptyElim i
  wdOf := fun i => isEmptyElim i
  wdOf_dim := fun i => isEmptyElim i
  wdOf_unr := fun i => isEmptyElim i
  wdOf_frob := fun i => isEmptyElim i
  wdOf_ine := fun i => isEmptyElim i
  wdOf_mono0 := fun i => isEmptyElim i
  IsCrysW := fun i => isEmptyElim i
  IsPotCrysW := fun i => isEmptyElim i
  IsdRW := fun i => isEmptyElim i
  jumpsW := fun i => isEmptyElim i
  wdOf_unrL := fun i => isEmptyElim i
  wdOf_mono0L := fun i => isEmptyElim i
  jumpsInf := fun i => isEmptyElim i
  locAutHodgeTateWeightsLevelZero := fun i => isEmptyElim i
  jumpsInf_def := fun i => isEmptyElim i
  locAut_hodgeTateWeightsLevelZero_def := fun i => isEmptyElim i
  chi_mu := fun i => isEmptyElim i
  kFbar := fun i => isEmptyElim i
section Inst
variable (N : NData R H what₂) [IsEmpty N.Loc] (A₀ : NAut N)
    (τ : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ) (γ : Fin 2 → PlE H → G H.E N.Om)
def tie : WDTie N (wdAut N A₀ τ γ) where
  e := fun _ => Equiv.refl _
  dim := fun _ _ => rfl
  zero := fun _ => rfl
  sum := fun _ _ _ => rfl
  tw := fun _ _ _ => rfl
  char := fun _ _ _ _ => rfl
  mono0 := fun _ _ => Iff.rfl
  unr := fun _ _ => Iff.rfl
  frobEig := fun _ _ _ => rfl
  tempered := fun _ _ => Iff.rfl
  inePol := fun _ _ _ _ => rfl
end Inst
section Laws
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {B : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver B w}
open TensorProduct
end Laws
section Gen
variable {N : NData R H what₂} {A : NAut N}
end Gen
section Rigid
variable (N : NData R H what₂) [IsEmpty N.Loc] (A₀ : NAut N)
    (τ : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ) (γ : Fin 2 → PlE H → G H.E N.Om)
def ev (w : PlE H) (p : (Σ a : ℕ, {_ε : ℤˣ // a = 1}) × ℝ) : ℂ :=
  ((p.1.2.1 : ℤ) : ℂ) * ((normV w : ℕ) : ℂ) ^ ((p.2 : ℝ) : ℂ)
end Rigid
end GlobalTheory.RowTie.Model


