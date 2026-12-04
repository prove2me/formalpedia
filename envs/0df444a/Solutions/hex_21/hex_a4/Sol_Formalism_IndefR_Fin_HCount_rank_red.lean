-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.rank_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:05:47.930179+00:00
-- url     : https://prove2.me/submissions/7f839b7c-9c46-4203-aa94-34b6deffdfa3

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_56.hex_65.Thm_Formalism_IndefR_Fin_HCount_liftM_map
import Theorems.hex_12.hex_49.Thm_Formalism_IndefR_Fin_HCount_map_subtype_injective
import Theorems.hex_36.hex_99.Thm_Formalism_IndefR_Fin_HCount_liftM_mul
import Theorems.hex_d0.hex_30.Thm_Formalism_IndefR_Fin_HCount_redM_eq
import Theorems.hex_de.hex_34.Thm_Formalism_IndefR_Fin_HCount_finrank_ker_mulVecLin
import Theorems.hex_98.hex_7b.Thm_Formalism_IndefR_Fin_HCount_residue_unif_eq_zero
import Theorems.hex_25.hex_62.Thm_Formalism_IndefR_Fin_HCount_det_eq_pow_mul
import Theorems.hex_28.hex_92.Thm_Formalism_IndefR_Fin_HCount_nat_le_of_enat_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
variable [IsDiscreteValuationRing O]
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {n : Type} [Fintype n] [DecidableEq n] {e : ℕ} {γ : GL n L}
    (h1 : IntM O (γ : Matrix n n L)) (h2 : IntM O ((ϖ : L) • ((γ⁻¹ : GL n L) : Matrix n n L)))
    {u : O} (hu : IsUnit u) (hd : (γ : Matrix n n L).det = (ϖ : L) ^ e * u) :
    e ≤ Fintype.card n ∧ (redM O (γ : Matrix n n L)).rank = Fintype.card n - e := by
  classical
  set M := liftM O _ h1 with hMdef
  set M2 := liftM O _ h2 with hM2def
  have hMM : M * M2 = ϖ • (1 : Matrix n n O) := by
    apply map_subtype_injective O
    change (M * M2).map O.subtype = (ϖ • (1 : Matrix n n O)).map O.subtype
    rw [hMdef, hM2def, liftM_mul, Matrix.mul_smul, Units.mul_inv]
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul]
    split_ifs <;> simp
  have hdetM : M.det = ϖ ^ e * u := by
    apply Subtype.val_injective
    have h := RingHom.map_det O.subtype M
    simp only [Subring.coe_subtype] at h
    rw [h]
    change (M.map O.subtype).det = _
    rw [hMdef, liftM_map, hd]
    push_cast; rfl
  have hprod : M.det * M2.det = ϖ ^ Fintype.card n := by
    rw [← Matrix.det_mul, hMM, Matrix.det_smul, Matrix.det_one, mul_one]
  have hredM : redM O (γ : Matrix n n L) = M.map (IsLocalRing.residue O) := redM_eq O _ h1
  set r1 := (M.map (IsLocalRing.residue O)).rank with hr1
  set r2 := (M2.map (IsLocalRing.residue O)).rank with hr2
  have hz : M.map (IsLocalRing.residue O) * M2.map (IsLocalRing.residue O) = 0 := by
    rw [← Matrix.map_mul, hMM]
    ext i j
    simp [Matrix.smul_apply, residue_unif_eq_zero O hϖ]
  have hr12 : r2 ≤ Fintype.card n - r1 := by
    rw [hr2, ← finrank_ker_mulVecLin]
    apply Submodule.finrank_mono
    rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hz,
      Matrix.zero_mulVec]
  have hr1le : r1 ≤ Fintype.card n := Matrix.rank_le_card_width _
  have hr2le : r2 ≤ Fintype.card n := Matrix.rank_le_card_width _
  obtain ⟨c1, hc1⟩ := det_eq_pow_mul O hϖ M
  obtain ⟨c2, hc2⟩ := det_eq_pow_mul O hϖ M2
  set v := IsDiscreteValuationRing.addVal O with hv
  have hvϖ : v ϖ = 1 := IsDiscreteValuationRing.addVal_uniformizer hϖ
  have hvu : v u = 0 := by
    have := IsDiscreteValuationRing.addVal_eq_zero_of_unit hu.unit
    simpa using this
  have hvpow : ∀ m : ℕ, v (ϖ ^ m) = m := by
    intro m; rw [IsDiscreteValuationRing.addVal_pow, hvϖ]; simp
  have hvM : v M.det = e := by
    rw [hdetM, IsDiscreteValuationRing.addVal_mul, hvpow, hvu, add_zero]
  have hA : Fintype.card n - r1 ≤ e := by
    have := hvM
    rw [hc1, IsDiscreteValuationRing.addVal_mul, hvpow] at this
    exact nat_le_of_enat_add this
  have hsum : (e : ℕ∞) + v M2.det = Fintype.card n := by
    rw [← hvM, ← IsDiscreteValuationRing.addVal_mul, hprod, hvpow]
  have hne : v M2.det ≠ ⊤ := by
    intro h; rw [h] at hsum; simp at hsum
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
  have hem : e + m = Fintype.card n := by
    rw [← hm] at hsum
    have h' : ((e + m : ℕ) : ℕ∞) = (Fintype.card n : ℕ∞) := by push_cast; exact hsum
    exact_mod_cast h'
  have hB : Fintype.card n - (M2.map (IsLocalRing.residue O)).rank ≤ m := by
    have h := hm.symm
    rw [hc2, IsDiscreteValuationRing.addVal_mul, hvpow] at h
    exact nat_le_of_enat_add h
  refine ⟨by omega, ?_⟩
  rw [hredM]
  omega
end Formalism.IndefR.Fin.HCount
