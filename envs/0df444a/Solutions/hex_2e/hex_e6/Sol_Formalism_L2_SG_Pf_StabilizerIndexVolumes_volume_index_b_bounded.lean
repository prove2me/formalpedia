-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:19:04.86896+00:00
-- url     : https://prove2.me/submissions/0fc8e2d7-6df8-4314-8939-840318126513

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_af.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexFiniteNonzero
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Definitions.hex_fa.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexAStable
import Definitions.hex_49.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBStable
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
import Definitions.hex_c0.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBBounded
import Theorems.hex_71.hex_75.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_pres_one
import Theorems.hex_97.hex_22.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_pres_mul
import Theorems.hex_c0.hex_aa.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_pres_of_aut
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_67.hex_57.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_coef_unique
import Theorems.hex_5e.hex_38.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_coord_exists
import Theorems.hex_ef.hex_d8.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_den_mat
import Theorems.hex_a6.hex_25.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_frame_indep
import Theorems.hex_ac.hex_92.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_matmul
import Theorems.hex_99.hex_e0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_star
import Theorems.hex_61.hex_f1.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lat_fun_bdd
import Theorems.hex_7a.hex_0e.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lat_smul_mem
import Theorems.hex_61.hex_b2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_det
import Theorems.hex_b3.hex_d8.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_nat_smul_mem
import Theorems.hex_8a.hex_63.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tri_exists
import Theorems.hex_21.hex_a0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_det
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution (D : D7) (u u' : D.what₂.Word)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
    (δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp)
    (M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) :
    BBdd D u u' F0 what₂ δ M := by
  intro hyps _ t w F' L U _ _ hN _
  obtain ⟨_, _, hL, _, _⟩ := hN
  have hT : ((Tu D u : ℕ) : D.host.E) ≠ 0 := by
    have := hyps.2.2.2.1.1.pos
    exact_mod_cast this.ne'
  have hlat : Submodule.IsLattice D.host.E t.lam := (hyps.2.2.2.2.2.1 t.lam t.mem).1.1
  have hf := frame_indep F0 hT
  have hLi : L⁻¹ * L = 1 := nonsing_inv_mul _ (by rw [lo_det hL]; exact isUnit_one)
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv _ (by rw [lo_det hL]; exact isUnit_one)

  have key : ∀ a ∈ stabAut D u u' F0 what₂ t F' L, ∃ g : GLR D, Pres t.lam F0.fvec (g : MatR D) ∧
      Pres t.lam F0.fvec ((g⁻¹ : GLR D) : MatR D) ∧ (a : MatR D) = L⁻¹ * (g : MatR D).conjTranspose * L := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, ⟨hsF, _⟩, uu, huu, hx⟩ := hx
      obtain ⟨⟨_, hgm⟩, hf1, hf2⟩ := hsF
      obtain ⟨uu0, huu0, hu0⟩ := tri_exists F0 s hf1 hf2
      have heq : uu = uu0 := coef_unique hf (fun b => s (F0.fvec b)) uu uu0 huu hu0
      subst heq
      have hdet : IsUnit uu.det := by rw [up_det huu0]; exact isUnit_one
      obtain ⟨h1, h2⟩ := pres_of_aut t.lam F0.fvec s hgm uu huu hdet
      refine ⟨Matrix.nonsingInvUnit uu hdet, h1, ?_, hx⟩
      rw [Matrix.coe_units_inv]; exact h2
    | one =>
      refine ⟨1, pres_one _ _, by simpa using pres_one t.lam F0.fvec, ?_⟩
      simp [hLi]
    | mul x y _ _ hx hy =>
      obtain ⟨g1, h11, h12, e1⟩ := hx
      obtain ⟨g2, h21, h22, e2⟩ := hy
      refine ⟨g2 * g1, ?_, ?_, ?_⟩
      · rw [Units.val_mul]; exact pres_mul _ _ h21 h11
      · rw [_root_.mul_inv_rev, Units.val_mul]; exact pres_mul _ _ h12 h22
      · rw [Units.val_mul, Units.val_mul, e1, e2, Matrix.conjTranspose_mul]
        calc L⁻¹ * (g1 : MatR D).conjTranspose * L * (L⁻¹ * (g2 : MatR D).conjTranspose * L)
            = L⁻¹ * (g1 : MatR D).conjTranspose * (L * L⁻¹) * (g2 : MatR D).conjTranspose * L := by
              simp only [Matrix.mul_assoc]
          _ = L⁻¹ * ((g1 : MatR D).conjTranspose * (g2 : MatR D).conjTranspose) * L := by
              rw [hLL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    | inv x _ hx =>
      obtain ⟨g, h1, h2, e⟩ := hx
      refine ⟨g⁻¹, h2, by rw [inv_inv]; exact h1, ?_⟩
      rw [Matrix.coe_units_inv, e]
      apply Matrix.inv_eq_left_inv
      have hg : ((g⁻¹ : GLR D) : MatR D).conjTranspose * (g : MatR D).conjTranspose = 1 := by
        rw [← Matrix.conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.conjTranspose_one]
      calc L⁻¹ * ((g⁻¹ : GLR D) : MatR D).conjTranspose * L * (L⁻¹ * (g : MatR D).conjTranspose * L)
          = L⁻¹ * ((g⁻¹ : GLR D) : MatR D).conjTranspose * (L * L⁻¹) * (g : MatR D).conjTranspose * L := by
            simp only [Matrix.mul_assoc]
        _ = L⁻¹ * (((g⁻¹ : GLR D) : MatR D).conjTranspose * (g : MatR D).conjTranspose) * L := by
            rw [hLL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hg, Matrix.mul_one, hLi]

  obtain ⟨φ, hφ⟩ := coord_exists hf
  obtain ⟨m1, hm1, hb1⟩ := lat_fun_bdd t.lam hlat φ
  have hmc : ∀ c, ∃ m : ℕ, m ≠ 0 ∧ (m : D.host.E) • F0.fvec c ∈ t.lam := fun c => lat_smul_mem t.lam hlat _
  choose mc hmc0 hmcL using hmc
  set m2 : ℕ := ∏ c, mc c with hm2
  have hm20 : m2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hmc0 c
  have hm2L : ∀ c, (m2 : D.host.E) • F0.fvec c ∈ t.lam := by
    intro c
    have : (m2 : D.host.E) • F0.fvec c = ((∏ j ∈ Finset.univ.erase c, mc j : ℕ) : D.host.E) • ((mc c : D.host.E) • F0.fvec c) := by
      rw [smul_smul, hm2, ← Finset.mul_prod_erase Finset.univ mc (Finset.mem_univ c)]; push_cast; ring_nf
    rw [this]; exact nat_smul_mem _ _ (hmcL c)
  have hcoord : ∀ y : Fin (D.R.rS + 1) → D.host.E, ∀ i, φ i (∑ c, y c • F0.fvec c) = y i := by
    intro y i
    simp [map_sum, hφ]
  obtain ⟨mL, hmL, hbL⟩ := den_mat L
  obtain ⟨mL', hmL', hbL'⟩ := den_mat L⁻¹
  refine ⟨mL' * (m1 * m2) * mL, by positivity, ?_⟩
  intro a ha i j
  obtain ⟨g, hg, _, hag⟩ := key a ha
  have hgb : ∀ i j, IntE (((m1 * m2 : ℕ) : D.host.E) * (g : MatR D) i j) := by
    intro i j
    let x : Fin (D.R.rS + 1) → D.host.E := fun k => if k = j then (m2 : D.host.E) else 0
    have hx : Xi t.lam F0.fvec x := by
      unfold Xi
      simp only [x, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hm2L j
    have h1 := hb1 _ (hg x hx) i
    rw [hcoord] at h1
    have h2 : ((g : MatR D) *ᵥ x) i = (g : MatR D) i j * (m2 : D.host.E) := by
      simp [x, Matrix.mulVec, dotProduct]
    rw [h2] at h1
    have h3 : ((m1 * m2 : ℕ) : D.host.E) * (g : MatR D) i j = (m1 : D.host.E) * ((g : MatR D) i j * (m2 : D.host.E)) := by
      push_cast; ring
    rw [h3]; exact h1
  have hgt : ∀ i j, IntE (((m1 * m2 : ℕ) : D.host.E) * (g : MatR D).conjTranspose i j) := by
    intro i j
    have := intE_star (hgb j i)
    rw [star_mul', star_natCast] at this
    simpa [Matrix.conjTranspose_apply] using this
  have h4 := intE_matmul (intE_matmul hbL' hgt) hbL i j
  rw [hag]; exact h4
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
