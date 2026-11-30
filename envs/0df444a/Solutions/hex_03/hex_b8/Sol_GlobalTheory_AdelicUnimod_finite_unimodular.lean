-- Prove2me | solution 1 for GlobalTheory.AdelicUnimod.finite_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:17:03.092236+00:00
-- url     : https://prove2.me/submissions/c332d48a-d2fb-4dd0-bede-b8344f156fcc

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Theorems.hex_11.hex_2a.Thm_GlobalTheory_AdelicUnimod_mul_mulVec_UJ
import Theorems.hex_e7.hex_eb.Thm_GlobalTheory_AdelicUnimod_exists_framed
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_AdelicUnimod_exists_char_eq
import Theorems.hex_fa.hex_36.Thm_GlobalTheory_AdelicUnimod_map_mul_right_eq
import Theorems.hex_2b.hex_59.Thm_GlobalTheory_AdelicUnimod_modular_involution
import Theorems.hex_16.hex_c4.Thm_GlobalTheory_AdelicUnimod_modular_compact
import Theorems.hex_e0.hex_32.Thm_GlobalTheory_AdelicUnimod_exists_involution
import Theorems.hex_f0.hex_32.Thm_GlobalTheory_AdelicUnimod_sigR_sigR
import Theorems.hex_0c.hex_f1.Thm_GlobalTheory_AdelicUnimod_exists_split_tensor
import Theorems.hex_b6.hex_d4.Thm_GlobalTheory_AdelicUnimod_mulVec_mem
import Theorems.hex_d3.hex_53.Thm_GlobalTheory_AdelicUnimod_exists_skew
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_e1.Thm_Formalism_UG_P_adelstabL_lower
import Theorems.hex_69.hex_9d.Thm_Formalism_UG_P_adelstabL_upper
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology
import Theorems.hex_38.hex_8f.Thm_GlobalTheory_CongTop_exists_topology
import Theorems.hex_16.hex_7d.Thm_GlobalTheory_CongTop_isOpen_isCompact_of_bounds
import Theorems.hex_bc.hex_8a.Thm_GlobalTheory_CongTop_isUnit_levelafC
import Theorems.hex_b7.hex_8c.Thm_GlobalTheory_CongTop_top_eq
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain Formalism.UG
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AdelicUnimod
namespace GlobalTheory.AdelicUnimod
theorem _root_.solution (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] (g : I.Gf) :
    Measure.map (fun x => x * g) μf = μf := by
  obtain ⟨_, _, _, hKc, hKo, -, -⟩ := GlobalTheory.CongTop.adelic_topology I
  obtain ⟨t, hr, h2, hsc, ho, hc, hσ, h0⟩ := GlobalTheory.CongTop.exists_topology I.F I.E I.cm.sig
  have hL : I.Lf = Formalism.UG.latS (F := I.F) (Af I.F) (IntAf I.F I.E) I.L := by
    unfold AutInst.Lf lamAf Formalism.UG.latS
    rw [Set.image_eq_range]
    rfl
  obtain ⟨c, hc0, hlow⟩ := Formalism.UG.P.adelstabL_lower (F := I.F) I.L I.L_span
  obtain ⟨d, hd0, hup⟩ := Formalism.UG.P.adelstabL_upper (F := I.F) I.L (Module.Finite.iff_fg.2 I.L_fg)
  rw [← hL] at hlow hup
  have hun : ∀ g : ℕ, 1 ≤ g → IsUnit (g : I.E ⊗[I.F] Af I.F) := fun g hg => by
    have : (g : I.E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have := this.isUnit.map (Formalism.UG.inclE (F := I.F) (Af I.F))
    rwa [map_natCast] at this
  obtain ⟨u, hu⟩ := GlobalTheory.CongTop.isUnit_levelafC I.F I.E hc0
  obtain ⟨v, hv⟩ := GlobalTheory.CongTop.isUnit_levelafC I.F I.E hd0
  rw [← hu] at hlow
  rw [← hv] at hup
  obtain ⟨hΛo, hΛc⟩ := GlobalTheory.CongTop.isOpen_isCompact_of_bounds _ ho hc I.Lf u v hlow hup
  have hsing : ∀ j, (Pi.single j (u : I.E ⊗[I.F] Af I.F) : Fin I.n → _) ∈ I.Lf := fun j => by
    convert hlow (Pi.single j 1) fun i => ?_ using 1
    · funext i
      by_cases h : i = j <;> simp [h]
    · rw [Pi.single_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
  have htop := GlobalTheory.CongTop.top_eq hΛo hΛc u hsing hun h0 _ I.topf I.topf_group I.topf_open I.topf_basis
  have hss : ∀ x, I.cm.sig (I.cm.sig x) = x := fun x => star_star x
  obtain ⟨M, hM⟩ := exists_framed (σ := starRingEnd I.E) hss I.J_herm I.J_det
  have hF : Framed (sigR I.cm.sig (Af I.F)) (I.J.map (inclE (F := I.F) (Af I.F))) (M.map (inclE (Af I.F))) :=
    hM.map fun x => rfl
  obtain ⟨T, hTc, hT, hT'⟩ := exists_involution hσ (sigR_sigR hss _) hF
  have hTc' : @Continuous I.Gf I.Gf I.topf I.topf T := by
    rw [htop]
    exact hTc
  obtain ⟨δ, hδ, hσδ⟩ := exists_skew I
  obtain ⟨B, _, σ', π, e, h1, h2, h3, h4, h5, h6, h7⟩ := exists_split_tensor I.cm.sig hδ hσδ
    (κ := Bool × Fin I.n × Fin I.n) fun p => (u⁻¹ : _ˣ) * (v⁻¹ : _ˣ) *
      (I.fmat (bif p.1 then g else g⁻¹) - 1) p.2.1 p.2.2
  obtain ⟨k, hk, hk', hkg⟩ := exists_char_eq h1 h2 h3 h4 h5 (sigR_sigR hss _) hF h6
    (Measure.modularCharacter (G := I.Gf))
    (fun x x' h => by
      rw [hT' x x' h]
      exact modular_involution (G := I.Gf) T hTc' hT x) g
  have hkK : k ∈ (stabGL I.Lf).subgroupOf (UPts I.cm.sig I.J (Af I.F)) := fun y => ⟨fun hy =>
    mulVec_mem _ _ u v hlow hup hk (fun i j => h7 (true, i, j)) hy, fun hy => by
      have := mulVec_mem _ _ u v hlow hup hk' (fun i j => h7 (false, i, j)) hy
      have e1 : mat k⁻¹ *ᵥ (mat k *ᵥ y) = y := by
        rw [← mul_mulVec_UJ, inv_mul_cancel]
        exact one_mulVec y
      exact e1 ▸ this⟩
  have h8 := modular_compact (G := I.Gf) _ hKo hKc hkK
  rw [map_mul_right_eq, show Measure.modularCharacter g = 1 from hkg.symm.trans h8, one_smul]
end GlobalTheory.AdelicUnimod
