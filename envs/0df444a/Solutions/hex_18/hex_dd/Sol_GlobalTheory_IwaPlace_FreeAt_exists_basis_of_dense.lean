-- Prove2me | solution 1 for GlobalTheory.IwaPlace.FreeAt.exists_basis_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:08:35.425285+00:00
-- url     : https://prove2.me/submissions/b5ec58ad-c8bd-4eaa-86fd-2afe42b9e602

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_29.hex_28.Thm_GlobalTheory_AdelicU_Supp_compFin_singleTens_self
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_AdelicU_Supp_compInf_singleTens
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
import Theorems.hex_21.hex_16.Thm_GlobalTheory_Grow_ModGrowth_of_le
import Theorems.hex_5e.hex_d5.Thm_GlobalTheory_Grow_RapidDec_of_le
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.AdelicU.Supp.compFin_singleTens_self
attribute [local simp] GlobalTheory.AdelicU.Supp.compInf_singleTens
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.FreeAt
namespace GlobalTheory.IwaPlace.FreeAt
theorem _root_.solution {A E : Type} [CommRing A] [Field E] [NumberField E] (ι : E →+* A) (ε : A)
    (O : NonUnitalSubring A) (n : ℕ) (Λ : AddSubgroup (Fin n → A)) (hε : ε * ε = ε) (hOε : ∀ a ∈ O, ε * a = a)
    (hint : ∀ u : 𝓞 E, ε * ι u ∈ O)
    (hdense : ∀ T : ℕ, 0 < T → ∀ a ∈ O, ∃ u : 𝓞 E, ∃ z ∈ O, a = ε * ι u + T * z)
    (hframe : ∀ L : Submodule (𝓞 E) (Fin n → E), L.FG → Submodule.span E (L : Set (Fin n → E)) = ⊤ →
      ∃ (B : GL (Fin n) E) (c : E), c ≠ 0 ∧ ε * ι c⁻¹ ∈ O ∧
        (∀ x ∈ L, ∀ i, c * (((B⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ x) i ∈ (algebraMap (𝓞 E) E).range) ∧
        ∀ j, (fun i => c * (B : Matrix (Fin n) (Fin n) E) i j) ∈ L)
    (hst : ∀ a ∈ O, ∀ y ∈ Λ, a • y ∈ Λ)
    (m : ℕ) (hm : 0 < m) (hmΛ : ∀ y : Fin n → A, (∀ i, y i ∈ O) → (m : A) • y ∈ Λ)
    (N : ℕ) (hN : 0 < N) (hNΛ : ∀ y ∈ Λ, ∀ i, (N : A) * y i ∈ O) :
    ∃ β β' : Matrix (Fin n) (Fin n) A, (∀ i j, ε * β i j = β i j) ∧ (∀ i j, ε * β' i j = β' i j) ∧
      β * β' = ε • (1 : Matrix (Fin n) (Fin n) A) ∧ β' * β = ε • (1 : Matrix (Fin n) (Fin n) A) ∧
      ∀ y : Fin n → A, (∀ i, ε * y i = y i) → (y ∈ Λ ↔ ∀ i, (β' *ᵥ y) i ∈ O) := by
  classical
  have hN0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hm0 : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hεO : ε ∈ O := by simpa using hint 1
  let L : Submodule (𝓞 E) (Fin n → E) :=
    { carrier := {x | (∀ i, ∃ u : 𝓞 E, (N : E) * x i = u) ∧ (fun i => ε * ι (x i)) ∈ Λ}
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨fun i => ?_, ?_⟩
        · obtain ⟨u, hu⟩ := hx i
          obtain ⟨w, hw⟩ := hy i
          exact ⟨u + w, by rw [Pi.add_apply, mul_add, hu, hw]; simp⟩
        · convert add_mem hx' hy' using 1
          funext i
          simp [mul_add]
      zero_mem' := ⟨fun i => ⟨0, by simp⟩, by
        convert zero_mem Λ using 1
        funext i
        simp⟩
      smul_mem' := by
        rintro c x ⟨hx, hx'⟩
        refine ⟨fun i => ?_, ?_⟩
        · obtain ⟨u, hu⟩ := hx i
          refine ⟨c * u, ?_⟩
          rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm, hu]
          simp
        · convert hst _ (hint c) _ hx' using 1
          funext i
          rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, smul_eq_mul, map_mul]
          show ε * (ι c * ι (x i)) = _
          linear_combination (-(ι c * ι (x i))) * hε }
  have hL : ∀ x, x ∈ L ↔ (∀ i, ∃ u : 𝓞 E, (N : E) * x i = u) ∧ (fun i => ε * ι (x i)) ∈ Λ := fun x => Iff.rfl
  have hfg : L.FG := by
    refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range fun j : Fin n => (Pi.single j (N : E)⁻¹ : Fin n → E))) ?_
    intro x hx
    choose u hu using hx.1
    have : x = ∑ j, u j • (Pi.single j (N : E)⁻¹ : Fin n → E) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj.symm]) (by simp)]
      rw [Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def]
      show _ = (u i : E) * _
      rw [← hu i]
      field_simp
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hme : ∀ j, (Pi.single j (m : E) : Fin n → E) ∈ L := by
    intro j
    refine (hL _).2 ⟨fun i => ?_, ?_⟩
    · by_cases h : i = j
      · subst h
        exact ⟨(N * m : ℕ), by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne h]⟩
    · convert hmΛ (Pi.single j ε) (fun i => ?_) using 1
      · funext i
        by_cases h : i = j
        · subst h
          simp [mul_comm]
        · simp [Pi.single_eq_of_ne h]
      · by_cases h : i = j
        · subst h
          simpa using hεO
        · simp [Pi.single_eq_of_ne h]
  have hspan : Submodule.span E (L : Set (Fin n → E)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun E (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have : Pi.basisFun E (Fin n) j = (m : E)⁻¹ • (Pi.single j (m : E) : Fin n → E) := by
      rw [← Pi.single_smul', smul_eq_mul, inv_mul_cancel₀ hm0, Pi.basisFun_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hme j))
  obtain ⟨B, c, hc0, hc, hB1, hB2⟩ := hframe L hfg hspan
  set B' : Matrix (Fin n) (Fin n) E := ((B⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) with hB'
  have h1 : ∀ x ∈ L, ∀ i, ε * ι ((B' *ᵥ x) i) ∈ O := by
    intro x hx i
    obtain ⟨u, hu⟩ := hB1 x hx i
    have : (B' *ᵥ x) i = c⁻¹ * u := by
      show _ = c⁻¹ * algebraMap _ _ u
      rw [hu]; field_simp
    convert mul_mem hc (hint u) using 1
    rw [this, map_mul]
    linear_combination (-(ι c⁻¹ * ι u)) * hε
  have h2 : ∀ j, (fun i => ε * ι ((B : Matrix (Fin n) (Fin n) E) i j)) ∈ Λ := by
    intro j
    convert hst _ hc _ ((hL _).1 (hB2 j)).2 using 1
    funext i
    have : ι c⁻¹ * ι c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    linear_combination (-(ι (B.1 i j))) * hε - ε * ε * ι (B.1 i j) * this
  have hmul : ∀ X Y : Matrix (Fin n) (Fin n) E, X * Y = 1 →
      (ε • X.map ι) * (ε • Y.map ι) = ε • (1 : Matrix (Fin n) (Fin n) A) := by
    intro X Y h
    rw [smul_mul_smul_comm, hε, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have hββ' := hmul B B' (by simp [hB'])
  refine ⟨ε • (B : Matrix (Fin n) (Fin n) E).map ι, ε • B'.map ι, fun i j => ?_, fun i j => ?_, hββ',
    hmul B' B (by simp [hB']), fun y hy => ⟨fun hyΛ i => ?_, fun h => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hε]
  · rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hε]
  · choose u z hz huz using fun k => hdense (N * m) (Nat.mul_pos hN hm) _ (hNΛ y hyΛ k)
    have hNι : ι (N : E)⁻¹ * (N : A) = 1 := by rw [← map_natCast ι, ← map_mul, inv_mul_cancel₀ hN0, map_one]
    have hyk : ∀ k, y k = ε * ι ((N : E)⁻¹ * u k) + m * z k := by
      intro k
      have := huz k
      rw [Nat.cast_mul] at this
      rw [map_mul]
      linear_combination ι (N : E)⁻¹ * this - (y k - m * z k) * hNι
    have hx : (fun k => (N : E)⁻¹ * u k) ∈ L := by
      refine (hL _).2 ⟨fun k => ⟨u k, by field_simp⟩, ?_⟩
      convert sub_mem hyΛ (hmΛ z hz) using 1
      funext k
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hyk k, add_sub_cancel_right]
    have e : ((ε • B'.map ι) *ᵥ y) i = ε * ι ((B' *ᵥ fun k => (N : E)⁻¹ * u k) i) +
        ∑ k, (ε * ι ((B' *ᵥ (Pi.single k (m : E) : Fin n → E)) i)) * z k := by
      simp only [Matrix.mulVec_single, Matrix.mulVec, dotProduct_single]
      simp only [dotProduct, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hyk k, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul ι (B' i k), map_mul ι (B' i k), map_natCast]
      linear_combination (ι (B' i k) * ι ((N : E)⁻¹ * u k)) * hε
    rw [e]
    exact add_mem (h1 _ hx i) (sum_mem fun k _ => mul_mem (h1 _ (hme k) i) (hz k))
  · have e : y = ∑ j, ((ε • B'.map ι) *ᵥ y) j • fun i => ε * ι ((B : Matrix (Fin n) (Fin n) E) i j) := by
      funext i
      have := congrFun (congrArg (· *ᵥ y) hββ') i
      simp only [← Matrix.mulVec_mulVec] at this
      rw [Matrix.smul_mulVec ε (1 : Matrix (Fin n) (Fin n) A), Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hy] at this
      rw [← this, Finset.sum_apply]
      generalize (ε • B'.map ι) *ᵥ y = w
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.map_apply, mul_comm]
    rw [e]
    exact sum_mem fun j _ => hst _ (h j) _ (h2 j)
end GlobalTheory.IwaPlace.FreeAt
