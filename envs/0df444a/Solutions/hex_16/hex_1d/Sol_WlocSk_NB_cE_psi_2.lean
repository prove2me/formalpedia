-- Prove2me | solution 2 for WlocSk.NB.cE_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T14:22:08.074591+00:00
-- url     : https://prove2.me/submissions/32f863db-efeb-428f-ac56-1e8b94b49dd4

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_a6.hex_42.Thm_WlocSk_NB_cB_psi
import Theorems.hex_0e.hex_82.Thm_WlocSk_NB_cF_psi
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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


attribute [local simp] WlocSk.NB.mk_ee
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ww
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_ss
section
open Matrix Formalism.QuantumDeterminants
noncomputable section
namespace WlocSk.NB
variable {k r : ℕ}
section mk
variable (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ)
private theorem hpkE_lemma (a : Fin r) (y : Fin (2 * r + k + 1)) :
    Hpk k r (posE k r (Sum.inl a)) y = if y = posE k r (Sum.inr (Sum.inr a)) then 1 else 0 := by
  have v1 : ((posE k r (Sum.inl a) : Fin (2 * r + k + 1)) : ℕ) = a := rfl
  have v3 : ((posE k r (Sum.inr (Sum.inr a)) : Fin (2 * r + k + 1)) : ℕ) = 2 * r + k - a := rfl
  have ha := a.isLt
  have hy := y.isLt
  simp only [Hpk, Fin.ext_iff, v1, v3]
  split_ifs <;> first | rfl | (exfalso; omega)
private theorem hpkW_lemma_2 (c : Fin (k + 1)) (y : Fin (2 * r + k + 1)) :
    Hpk k r (posE k r (Sum.inr (Sum.inl c))) y =
      if y = posE k r (Sum.inr (Sum.inl c)) then (if c.val = k then -1 else 1) else 0 := by
  have v2 : ((posE k r (Sum.inr (Sum.inl c)) : Fin (2 * r + k + 1)) : ℕ) = r + c := rfl
  have hc := c.isLt
  have hy := y.isLt
  simp only [Hpk, Fin.ext_iff, v2]
  split_ifs <;> first | rfl | (exfalso; omega)
private theorem hpkS_lemma_3 (a : Fin r) (y : Fin (2 * r + k + 1)) :
    Hpk k r (posE k r (Sum.inr (Sum.inr a))) y = if y = posE k r (Sum.inl a) then 1 else 0 := by
  have v1 : ((posE k r (Sum.inl a) : Fin (2 * r + k + 1)) : ℕ) = a := rfl
  have v3 : ((posE k r (Sum.inr (Sum.inr a)) : Fin (2 * r + k + 1)) : ℕ) = 2 * r + k - a := rfl
  have ha := a.isLt
  have hy := y.isLt
  simp only [Hpk, Fin.ext_iff, v1, v3]
  split_ifs <;> first | rfl | (exfalso; omega)
private theorem uhE_lemma_4 (g : Mx k r) (i j : Fin (2 * r + k + 1)) :
    (gᴴ * Hpk k r * g) i j =
      ∑ a : Fin r, star (g (posE k r (Sum.inl a)) i) * g (posE k r (Sum.inr (Sum.inr a))) j +
      (∑ c : Fin (k + 1), star (g (posE k r (Sum.inr (Sum.inl c))) i) *
          ((if c.val = k then -1 else 1) * g (posE k r (Sum.inr (Sum.inl c))) j) +
        ∑ a : Fin r, star (g (posE k r (Sum.inr (Sum.inr a))) i) * g (posE k r (Sum.inl a)) j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, ← (posE k r).sum_comp]
  simp only [Fintype.sum_sum_type, Matrix.conjTranspose_apply, Matrix.mul_apply, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end mk
end WlocSk.NB
end
end

set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
namespace WlocSk.NB
theorem _root_.solution {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) : cE (psiC g) = bE g := by
  have hu' : gᴴ * Hpk k r * g = Hpk k r := hu
  have hs : ∀ (P : Prop) [Decidable P], star (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
    intro P _
    split_ifs <;> simp
  unfold cE
  rw [cB_psi, cF_psi hc hu]
  ext j b
  have h := congrFun (congrFun hu' (posE k r (Sum.inr (Sum.inl j)))) (posE k r (Sum.inr (Sum.inr b)))
  rw [uhE_lemma_4, hpkW_lemma_2] at h
  have hww : ∀ c, g (posE k r (Sum.inr (Sum.inl c))) (posE k r (Sum.inr (Sum.inl j))) =
      if c = j then 1 else 0 := fun c => hc.ww c j
  have hsw : ∀ c, g (posE k r (Sum.inr (Sum.inr c))) (posE k r (Sum.inr (Sum.inl j))) = 0 := fun c => hc.sw c j
  have hB' : ∀ x y, g (posE k r (Sum.inl x)) (posE k r (Sum.inr (Sum.inl y))) = bB g x y := fun _ _ => rfl
  have hF' : ∀ x y, g (posE k r (Sum.inr (Sum.inr x))) (posE k r (Sum.inr (Sum.inr y))) = bF g x y :=
    fun _ _ => rfl
  have hE' : ∀ x y, g (posE k r (Sum.inr (Sum.inl x))) (posE k r (Sum.inr (Sum.inr y))) = bE g x y :=
    fun _ _ => rfl
  simp only [hww, hsw, hB', hF', hE', star_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, boole_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, (posE k r).apply_eq_iff_eq,
    Sum.inr.injEq, reduceCtorEq] at h
  have hd2 : (if (j : ℕ) = k then (-1 : ℂ) else 1) * (if (j : ℕ) = k then -1 else 1) = 1 := by
    split_ifs <;> norm_num
  rw [Matrix.neg_apply]
  unfold dD
  rw [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  clear hww hsw hB' hF' hE' hs hu' hu hc
  linear_combination (-(if (j : ℕ) = k then (-1 : ℂ) else 1)) * h + bE g j b * hd2
end WlocSk.NB
