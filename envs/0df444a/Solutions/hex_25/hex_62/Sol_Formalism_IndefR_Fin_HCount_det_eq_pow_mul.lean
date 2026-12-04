-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.det_eq_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:24:01.535999+00:00
-- url     : https://prove2.me/submissions/813c0719-29fa-40a7-8053-ba4f21697cf7

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_de.hex_34.Thm_Formalism_IndefR_Fin_HCount_finrank_ker_mulVecLin
import Theorems.hex_83.hex_2a.Thm_Formalism_IndefR_Fin_HCount_dvd_of_residue_eq_zero
import Theorems.hex_6a.hex_c5.Thm_Formalism_IndefR_Fin_HCount_prodEquivOfIsCompl_inl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {n : Type} [Fintype n] [DecidableEq n] (N : Matrix n n O) :
    ∃ c : O, N.det = ϖ ^ (Fintype.card n - (N.map (IsLocalRing.residue O)).rank) * c := by
  classical
  set Nb := N.map (IsLocalRing.residue O) with hNb
  set W := LinearMap.ker Nb.mulVecLin with hW
  obtain ⟨C, hC⟩ := W.exists_isCompl
  let bW := Module.finBasis (IsLocalRing.ResidueField O) W
  let bC := Module.finBasis (IsLocalRing.ResidueField O) C
  let b0 := (bW.prod bC).map (W.prodEquivOfIsCompl C hC)
  have hcard : Fintype.card (Fin (finrank (IsLocalRing.ResidueField O) W) ⊕
      Fin (finrank (IsLocalRing.ResidueField O) C)) = Fintype.card n := by
    have h1 := Module.finrank_eq_card_basis b0
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let e := Fintype.equivOfCardEq hcard
  let b := b0.reindex e
  have hb : ∀ w, b (e (Sum.inl w)) ∈ W := by
    intro w
    have : b (e (Sum.inl w)) = (bW w : n → IsLocalRing.ResidueField O) := by
      simp only [b, b0, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
      exact prodEquivOfIsCompl_inl W C hC (bW w)
    rw [this]; exact (bW w).2
  let Qb : Matrix n n (IsLocalRing.ResidueField O) := (Pi.basisFun (IsLocalRing.ResidueField O) n).toMatrix b
  have hQb : ∀ i j, Qb i j = b j i := by
    intro i j
    simp only [Qb, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  have hQbdet : Qb.det ≠ 0 := by
    have := (Pi.basisFun (IsLocalRing.ResidueField O) n).invertibleToMatrix b
    exact (isUnit_det_of_invertible Qb).ne_zero
  let Q : Matrix n n O := fun i j => Function.surjInv IsLocalRing.residue_surjective (Qb i j)
  have hQ : Q.map (IsLocalRing.residue O) = Qb := by
    ext i j; exact Function.surjInv_eq _ _
  have hQu : IsUnit Q.det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, RingHom.map_det]
    have : (IsLocalRing.residue O).mapMatrix Q = Qb := hQ
    rw [this]; exact hQbdet
  let J : Finset n := Finset.univ.map ⟨fun w => e (Sum.inl w), e.injective.comp Sum.inl_injective⟩
  have hJcard : J.card = finrank (IsLocalRing.ResidueField O) W := by
    simp [J]
  have hres : ∀ j ∈ J, ∀ i, IsLocalRing.residue O ((N * Q) i j) = 0 := by
    intro j hj i
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hj
    change IsLocalRing.residue O ((N * Q) i (e (Sum.inl w))) = 0
    have h1 : IsLocalRing.residue O ((N * Q) i (e (Sum.inl w))) = (Nb * Qb) i (e (Sum.inl w)) := by
      rw [← hQ, hNb, ← Matrix.map_mul]; rfl
    rw [h1]
    have h2 : (Nb * Qb) i (e (Sum.inl w)) = (Nb *ᵥ b (e (Sum.inl w))) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQb]
    rw [h2]
    have h3 : Nb *ᵥ b (e (Sum.inl w)) = 0 := hb w
    rw [h3]; rfl
  have hdiv : ∀ j ∈ J, ∀ i, ϖ ∣ (N * Q) i j := fun j hj i => dvd_of_residue_eq_zero O hϖ (hres j hj i)
  let c : n → n → O := fun i j => if h : j ∈ J then Classical.choose (hdiv j h i) else 0
  let N' : Matrix n n O := fun i j => if j ∈ J then c i j else (N * Q) i j
  let d : n → O := fun j => if j ∈ J then ϖ else 1
  have heq : N * Q = N' * Matrix.diagonal d := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal]
    by_cases h : j ∈ J
    · have hN' : N' i j = c i j := if_pos h
      have hd : d j = ϖ := if_pos h
      have hc : c i j = Classical.choose (hdiv j h i) := dif_pos h
      rw [hN', hd, hc, mul_comm]
      exact Classical.choose_spec (hdiv j h i)
    · have hN' : N' i j = (N * Q) i j := if_neg h
      have hd : d j = 1 := if_neg h
      rw [hN', hd, mul_one]
  have hprod : ∏ j, d j = ϖ ^ J.card := by
    simp only [d]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hdet : N.det * Q.det = N'.det * ϖ ^ J.card := by
    rw [← Matrix.det_mul, heq, Matrix.det_mul, Matrix.det_diagonal, hprod]
  refine ⟨N'.det * ↑(hQu.unit⁻¹), ?_⟩
  have hJ : J.card = Fintype.card n - Nb.rank := by
    rw [hJcard, hW, finrank_ker_mulVecLin]
  rw [← hJ]
  calc N.det = N.det * Q.det * ↑(hQu.unit⁻¹) := by
        rw [mul_assoc]
        have : Q.det * ↑(hQu.unit⁻¹) = 1 := by
          exact hQu.mul_val_inv
        rw [this, mul_one]
    _ = ϖ ^ J.card * (N'.det * ↑(hQu.unit⁻¹)) := by rw [hdet]; ring
end Formalism.IndefR.Fin.HCount
