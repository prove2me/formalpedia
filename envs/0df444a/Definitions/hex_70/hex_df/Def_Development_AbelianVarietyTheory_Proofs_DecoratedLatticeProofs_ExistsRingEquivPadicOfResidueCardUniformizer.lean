-- Prove2me | Definitions.hex_70.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRingEquivPadicOfResidueCardUniformizer
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRingEquivPadicOfResidueCardUniformizer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T20:55:12.450633+00:00
-- url     : https://prove2.me/theorems/70dfd9b5-5d87-5176-80c2-9f7b2f27abd2
-- title:
--   Exists Ring Equiv Padic Of Residue Card Uniformizer
-- statement:
--   Definitions and structural lemmas for Exists Ring Equiv Padic Of Residue Card Uniformizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsRingEquivPadicOfResidueCardUniformizer.lean

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
namespace GlobalTheory.QpChar
open IsLocalRing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {T : ℕ} [hT : Fact T.Prime]
theorem natCast_residue_eq_zero (hirr : Irreducible (T : 𝒪[k])) :
    ((T : ℕ) : ResidueField 𝒪[k]) = 0 := by
  rw [← map_natCast (IsLocalRing.residue 𝒪[k]), IsLocalRing.residue_eq_zero_iff]
  exact (IsLocalRing.mem_maximalIdeal _).mpr hirr.not_isUnit
theorem charP_residueField_of_irreducible (hirr : Irreducible (T : 𝒪[k])) : CharP (ResidueField 𝒪[k]) T :=
  (CharP.charP_iff_prime_eq_zero hT.out).mpr (natCast_residue_eq_zero hirr)
theorem maximalIdeal_eq (hirr : Irreducible (T : 𝒪[k])) :
    maximalIdeal 𝒪[k] = Ideal.span {(T : 𝒪[k])} :=
  hirr.maximalIdeal_eq
theorem dvd_of_residue (hirr : Irreducible (T : 𝒪[k])) (a : ℤ) :
    (T : 𝒪[k]) ∣ (a : 𝒪[k]) ↔ (T : ℤ) ∣ a := by
  haveI := charP_residueField_of_irreducible hirr
  constructor
  · intro h
    have h1 : (a : 𝒪[k]) ∈ maximalIdeal 𝒪[k] := by
      rw [maximalIdeal_eq hirr, Ideal.mem_span_singleton]
      exact h
    have h2 : ((a : ℤ) : ResidueField 𝒪[k]) = 0 := by
      rw [← map_intCast (IsLocalRing.residue 𝒪[k]), IsLocalRing.residue_eq_zero_iff]
      exact h1
    exact (CharP.intCast_eq_zero_iff (ResidueField 𝒪[k]) T a).mp h2
  · rintro ⟨c, rfl⟩
    exact ⟨(c : 𝒪[k]), by push_cast; ring⟩
theorem pow_dvd_intCast_iff (hirr : Irreducible (T : 𝒪[k])) (n : ℕ) (a : ℤ) :
    (T : 𝒪[k]) ^ n ∣ (a : 𝒪[k]) ↔ (T : ℤ) ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨b, rfl⟩ := (ih a).mp (dvd_trans (pow_dvd_pow _ n.le_succ) h)
      have hT0 : (T : 𝒪[k]) ^ n ≠ 0 := pow_ne_zero _ hirr.ne_zero
      have h' : (T : 𝒪[k]) ∣ (b : 𝒪[k]) := by
        rw [pow_succ] at h
        push_cast at h
        exact (mul_dvd_mul_iff_left hT0).mp h
      rw [pow_succ]
      exact mul_dvd_mul_left _ ((dvd_of_residue hirr b).mp h')
    · rintro ⟨c, rfl⟩
      exact ⟨(c : 𝒪[k]), by push_cast; ring⟩
theorem exists_residue_intCast (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) (y : 𝒪[k]) : ∃ b : ℤ, (T : 𝒪[k]) ∣ y - b := by
  haveI := charP_residueField_of_irreducible hirr
  haveI : NeZero T := ⟨hT.out.ne_zero⟩
  have hbij : Function.Bijective (ZMod.castHom (dvd_refl T) (ResidueField 𝒪[k])) :=
    (ZMod.castHom_injective _).bijective_of_nat_card_le (by rw [hcard, Nat.card_zmod])
  obtain ⟨q, hq⟩ := hbij.2 (IsLocalRing.residue 𝒪[k] y)
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective q
  refine ⟨b, ?_⟩
  rw [map_intCast, ← map_intCast (IsLocalRing.residue 𝒪[k])] at hq
  have h0 : IsLocalRing.residue 𝒪[k] (y - b) = 0 := by rw [map_sub, ← hq, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, maximalIdeal_eq hirr, Ideal.mem_span_singleton] at h0
  exact h0
theorem exists_intCast_sub (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) (n : ℕ) (x : 𝒪[k]) : ∃ a : ℤ, (T : 𝒪[k]) ^ n ∣ x - a := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, y, hy⟩ := ih
    obtain ⟨b, z, hz⟩ := exists_residue_intCast hcard hirr y
    refine ⟨a + (T : ℤ) ^ n * b, z, ?_⟩
    push_cast
    rw [pow_succ, mul_assoc, ← hz, mul_sub, ← hy]
    ring
theorem charP_quot (hirr : Irreducible (T : 𝒪[k])) (n : ℕ) :
    CharP (𝒪[k] ⧸ Ideal.span {(T : 𝒪[k]) ^ n}) (T ^ n) := by
  constructor
  intro m
  have h := pow_dvd_intCast_iff hirr n (m : ℤ)
  rw [Int.cast_natCast] at h
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(T : 𝒪[k]) ^ n})), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, h, ← Int.natCast_pow, Int.natCast_dvd_natCast]
end GlobalTheory.QpChar
namespace GlobalTheory.QpChar
open IsLocalRing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {T : ℕ} [hT : Fact T.Prime]
noncomputable def quotEquiv (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) (n : ℕ) :
    ZMod (T ^ n) ≃+* 𝒪[k] ⧸ Ideal.span {(T : 𝒪[k]) ^ n} :=
  letI := charP_quot hirr n
  RingEquiv.ofBijective (ZMod.castHom (dvd_refl _) _) ⟨ZMod.castHom_injective _, by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, ha⟩ := exists_intCast_sub hcard hirr n x
    refine ⟨a, ?_⟩
    rw [map_intCast, ← map_intCast (Ideal.Quotient.mk (Ideal.span {(T : 𝒪[k]) ^ n})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    exact (dvd_sub_comm).mp ha⟩
theorem quotEquiv_intCast (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) (n : ℕ) (a : ℤ) :
    quotEquiv hcard hirr n (a : ZMod (T ^ n)) = Ideal.Quotient.mk _ (a : 𝒪[k]) := by
  simp only [map_intCast]
noncomputable def red (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) (n : ℕ) : 𝒪[k] →+* ZMod (T ^ n) :=
  (quotEquiv hcard hirr n).symm.toRingHom.comp (Ideal.Quotient.mk _)
theorem red_eq (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) (n : ℕ) (x : 𝒪[k]) (a : ℤ) (h : (T : 𝒪[k]) ^ n ∣ x - a) :
    red hcard hirr n x = a := by
  have h1 : Ideal.Quotient.mk (Ideal.span {(T : 𝒪[k]) ^ n}) x = quotEquiv hcard hirr n (a : ZMod (T ^ n)) := by
    rw [quotEquiv_intCast, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact h
  show (quotEquiv hcard hirr n).symm (Ideal.Quotient.mk _ x) = _
  rw [h1, RingEquiv.symm_apply_apply]
theorem red_compat (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow T hk) (ZMod (T ^ k1))).comp (red hcard hirr k2) = red hcard hirr k1 := by
  refine RingHom.ext fun x => ?_
  obtain ⟨a, ha⟩ := exists_intCast_sub hcard hirr k2 x
  rw [RingHom.comp_apply, red_eq hcard hirr k2 x a ha, map_intCast,
    red_eq hcard hirr k1 x a (dvd_trans (pow_dvd_pow _ hk) ha)]
end GlobalTheory.QpChar
namespace GlobalTheory.QpChar
open IsLocalRing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {T : ℕ} [hT : Fact T.Prime]
theorem padic_intCast_mem_span_iff (m : ℕ) (c : ℤ) :
    (c : ℤ_[T]) ∈ Ideal.span {(T : ℤ_[T]) ^ m} ↔ (T : ℤ) ^ m ∣ c := by
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow]
theorem isAdicComplete_integer : IsAdicComplete (maximalIdeal 𝒪[k]) 𝒪[k] := by
  letI := IsTopologicalAddGroup.rightUniformSpace k
  haveI := isUniformAddGroup_of_addCommGroup (G := k)
  infer_instance
noncomputable def toPadic (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) : 𝒪[k] →+* ℤ_[T] :=
  PadicInt.lift (red_compat hcard hirr)
theorem toZModPow_toPadic (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) (n : ℕ) (x : 𝒪[k]) :
    PadicInt.toZModPow n (toPadic hcard hirr x) = red hcard hirr n x := by
  unfold toPadic
  rw [← RingHom.comp_apply, PadicInt.lift_spec]
theorem toPadic_injective (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) : Function.Injective (toPadic hcard hirr) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hdiv : ∀ n : ℕ, (T : 𝒪[k]) ^ n ∣ x := by
    intro n
    obtain ⟨a, ha⟩ := exists_intCast_sub hcard hirr n x
    have h1 := toZModPow_toPadic hcard hirr n x
    rw [hx, map_zero, red_eq hcard hirr n x a ha, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_pow, ← pow_dvd_intCast_iff hirr] at h1
    have h2 := dvd_add ha h1
    simpa using h2
  by_contra hne
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hirr
  obtain ⟨c, hc⟩ := hdiv (n + 1)
  have hT0 : (T : 𝒪[k]) ^ n ≠ 0 := pow_ne_zero _ hirr.ne_zero
  have hu' : (u : 𝒪[k]) = T * c := by
    apply mul_right_cancel₀ hT0
    rw [← hu, hc]
    ring
  exact hirr.not_isUnit (isUnit_of_dvd_unit ⟨c, hu'⟩ u.isUnit)
theorem toPadic_surjective (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) : Function.Surjective (toPadic hcard hirr) := by
  intro z
  haveI := isAdicComplete_integer (k := k)
  have hI : ∀ m : ℕ, ((maximalIdeal 𝒪[k]) ^ m • ⊤ : Submodule 𝒪[k] 𝒪[k]) = Ideal.span {(T : 𝒪[k]) ^ m} := by
    intro m
    rw [Ideal.smul_eq_mul, Ideal.mul_top, maximalIdeal_eq hirr, Ideal.span_singleton_pow]
  have key : ∀ m n : ℕ, m ≤ n →
      (T : 𝒪[k]) ^ m ∣ ((PadicInt.appr z n : ℕ) : 𝒪[k]) - ((PadicInt.appr z m : ℕ) : 𝒪[k]) := by
    intro m n hmn
    have h1 : (((PadicInt.appr z n : ℤ) - (PadicInt.appr z m : ℤ) : ℤ) : ℤ_[T]) ∈
        Ideal.span {(T : ℤ_[T]) ^ m} := by
      have e1 := Ideal.mem_span_singleton.mp (PadicInt.appr_spec m z)
      have e2 := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n z)
      rw [Ideal.mem_span_singleton]
      have h3 := dvd_sub e1 (dvd_trans (pow_dvd_pow _ hmn) e2)
      have h4 : (((PadicInt.appr z n : ℤ) - (PadicInt.appr z m : ℤ) : ℤ) : ℤ_[T]) =
          (z - (PadicInt.appr z m : ℤ_[T])) - (z - (PadicInt.appr z n : ℤ_[T])) := by
        push_cast
        ring
      rw [h4]
      exact h3
    have h2 := (pow_dvd_intCast_iff hirr m _).mpr ((padic_intCast_mem_span_iff m _).mp h1)
    push_cast at h2
    exact h2
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal 𝒪[k]) inferInstance
    (f := fun n => ((PadicInt.appr z n : ℕ) : 𝒪[k])) (fun {m n} hmn => by
      rw [SModEq.sub_mem, hI, Ideal.mem_span_singleton, dvd_sub_comm]
      exact key m n hmn)
  refine ⟨L, PadicInt.ext_of_toZModPow.mp fun n => ?_⟩
  have hLn : (T : 𝒪[k]) ^ n ∣ L - (((PadicInt.appr z n : ℕ) : ℤ) : 𝒪[k]) := by
    have h5 := hL n
    rw [SModEq.sub_mem, hI, Ideal.mem_span_singleton] at h5
    rw [Int.cast_natCast, dvd_sub_comm]
    exact h5
  have hz : z - (PadicInt.appr z n : ℤ_[T]) ∈
      RingHom.ker (PadicInt.toZModPow n : ℤ_[T] →+* ZMod (T ^ n)) := by
    rw [PadicInt.ker_toZModPow]
    exact PadicInt.appr_spec n z
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hz
  rw [toZModPow_toPadic, red_eq hcard hirr n L _ hLn, hz, map_natCast, Int.cast_natCast]
end GlobalTheory.QpChar
namespace GlobalTheory.QpChar
open IsLocalRing Filter Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {T : ℕ} [hT : Fact T.Prime]
noncomputable def intEquiv (hcard : Nat.card (ResidueField 𝒪[k]) = T)
    (hirr : Irreducible (T : 𝒪[k])) : 𝒪[k] ≃+* ℤ_[T] :=
  RingEquiv.ofBijective (toPadic hcard hirr) ⟨toPadic_injective hcard hirr, toPadic_surjective hcard hirr⟩
end GlobalTheory.QpChar
namespace GlobalTheory.QpChar
open IsLocalRing Filter Topology
end GlobalTheory.QpChar


