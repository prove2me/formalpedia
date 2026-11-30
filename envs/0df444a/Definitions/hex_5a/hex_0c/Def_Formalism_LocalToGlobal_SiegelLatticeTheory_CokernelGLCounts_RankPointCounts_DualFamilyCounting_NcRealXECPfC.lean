-- Prove2me | Definitions.hex_5a.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfC
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfC
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T14:26:58.394323+00:00
-- url     : https://prove2.me/theorems/5a0c0692-1440-522a-a533-8170b3f0b69d
-- title:
--   Nc Real XECPf C
-- statement:
--   Definitions and structural lemmas for Nc Real XECPf C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfC.lean

import Definitions.hex_54.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfB
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_bc.hex_7f.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_Lm_mem
import Theorems.hex_9e.hex_0c.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_dg_eI
import Theorems.hex_28.hex_c0.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_dg_esI
import Theorems.hex_7e.hex_6f.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_dg_wI
import Theorems.hex_f1.hex_43.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_gsgn_eI
import Theorems.hex_95.hex_2a.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_gsgn_esI
import Theorems.hex_0a.hex_45.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_gsgn_wI
import Theorems.hex_c0.hex_ca.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_gtau_eI
import Theorems.hex_d7.hex_42.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_gtau_esI
import Theorems.hex_1f.hex_40.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_gtau_wI
import Theorems.hex_12.hex_96.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_toC_fromC
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_64.hex_61.Thm_Formalism_MainNotions_OnePlaceEstimates_GapAndSizeRange_toC
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_6c.hex_f0.Thm_Formalism_NormUnitaryCountingLemmas_NMul_normSq_mul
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
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
import Theorems.hex_1d.hex_db.Thm_WlocSk_NB_posE_apply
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
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_ss
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_ww


set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
namespace Formalism.L2.SG.Pf.NcReal.JX.EC
open Formalism.QuantumDeterminants WlocSk.NB
open Formalism.MainNotions.BridgeCSB (Fil lieN adjH adjH_apply dg)
variable {k r : ℕ}
theorem sum_up {M : Type*} [AddCommMonoid M] (f : UP r → M) :
    ∑ a : Fin r, ∑ b : Fin r, (if h : a < b then f ⟨(a, b), h⟩ else 0) = ∑ p : UP r, f p := by
  classical
  rw [← Fintype.sum_prod_type' (fun a b => if h : a < b then f ⟨(a, b), h⟩ else 0)]
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij' (fun x _ => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
    (fun p _ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩) ?_ ?_ ?_ ?_ ?_ <;> simp
theorem nsq_star (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := Complex.normSq_conj z
theorem nsq_dD (j : Fin (k + 1)) : Complex.normSq (dD k j j) = 1 := by
  simp only [dD, Matrix.diagonal_apply_eq]
  split_ifs <;> simp
theorem nsq_A (x : CI k r → ℂ) (a b : Fin r) : Complex.normSq ((cA x - 1) a b) =
    if h : a < b then Complex.normSq (x (Sum.inl ⟨(a, b), h⟩)) else 0 := by
  simp only [Matrix.sub_apply, cA, Matrix.one_apply]
  by_cases h : a < b
  · simp [h, ne_of_lt h]
  · by_cases hab : a = b <;> simp [h, hab]
theorem nsq_K (x : CI k r → ℂ) (s : Fin r → ℝ) (a b : Fin r) : Complex.normSq (cK x s a b) =
    (if h : a < b then Complex.normSq (x (Sum.inr (Sum.inr ⟨(a, b), h⟩))) else 0) +
    (if h : b < a then Complex.normSq (x (Sum.inr (Sum.inr ⟨(b, a), h⟩))) else 0) +
    (if a = b then s a ^ 2 else 0) := by
  unfold cK
  by_cases h1 : a < b
  · have h2 : ¬ b < a := not_lt.mpr h1.le
    have h3 : a ≠ b := ne_of_lt h1
    simp [h1, h2, h3]
  · by_cases h2 : b < a
    · simp [h1, h2, (ne_of_lt h2).symm, Complex.normSq_neg, Complex.star_def, Complex.normSq_conj]
    · have h3 : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst h3
      simp [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal]
      ring
theorem sum_pos (F : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℝ) :
    ∑ i, ∑ j, F i j = ∑ p : Ix k r, ∑ q : Ix k r, F (posE k r p) (posE k r q) := by
  rw [← Equiv.sum_comp (posE k r) (fun i => ∑ j, F i j)]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Equiv.sum_comp (posE k r) (fun j => F (posE k r p) j)]
section blocks
variable (t : (CI k r → ℂ) × (Fin r → ℝ))
theorem b_ee : ∑ a : Fin r, ∑ b : Fin r, Complex.normSq (Lm t (eI k r a) (eI k r b)) =
    ∑ p : UP r, Complex.normSq (t.1 (Sum.inl p)) := by
  have hL : ∀ a b : Fin r, Lm t (eI k r a) (eI k r b) = (cA t.1 - 1) a b := by
    intro a b
    unfold Lm
    rw [Matrix.sub_apply, mk_ee, mk_ee, Matrix.zero_apply, sub_zero]
  simp only [hL, nsq_A]
  exact sum_up (fun p => Complex.normSq (t.1 (Sum.inl p)))
theorem b_ss : ∑ a : Fin r, ∑ b : Fin r, Complex.normSq (Lm t (esI k r a) (esI k r b)) =
    ∑ p : UP r, Complex.normSq (t.1 (Sum.inl p)) := by
  have hL : ∀ a b : Fin r, Complex.normSq (Lm t (esI k r a) (esI k r b)) = Complex.normSq ((cA t.1 - 1) b a) := by
    intro a b
    unfold Lm
    rw [Matrix.sub_apply, mk_ss, mk_ss, Matrix.zero_apply, sub_zero, Matrix.neg_apply,
      Matrix.conjTranspose_apply, Complex.normSq_neg, nsq_star]
  simp only [hL, nsq_A]
  rw [Finset.sum_comm]
  exact sum_up (fun p => Complex.normSq (t.1 (Sum.inl p)))
theorem b_ws : ∑ j : Fin (k + 1), ∑ b : Fin r, Complex.normSq (Lm t (wI k r j) (esI k r b)) =
    ∑ a : Fin r, ∑ j : Fin (k + 1), Complex.normSq (t.1 (Sum.inr (Sum.inl (a, j)))) := by
  simp only [Lm_ws, Complex.normSq_neg, Complex.normSq_mul, nsq_dD, nsq_star, one_mul]
  exact Finset.sum_comm
theorem b_es : ∑ a : Fin r, ∑ b : Fin r, Complex.normSq (Lm t (eI k r a) (esI k r b)) =
    2 * ∑ p : UP r, Complex.normSq (t.1 (Sum.inr (Sum.inr p))) + ∑ a : Fin r, t.2 a ^ 2 := by
  have hL : ∀ a b : Fin r, Lm t (eI k r a) (esI k r b) = cK t.1 t.2 a b := by
    intro a b
    unfold Lm
    rw [Matrix.sub_apply, mk_es, mk_es, Matrix.zero_apply, sub_zero]
  simp only [hL, nsq_K, Finset.sum_add_distrib]
  have h1 := sum_up (fun p => Complex.normSq (t.1 (Sum.inr (Sum.inr p))))
  have h2 : ∑ a : Fin r, ∑ b : Fin r, (if h : b < a then Complex.normSq (t.1 (Sum.inr (Sum.inr ⟨(b, a), h⟩))) else 0) =
      ∑ p : UP r, Complex.normSq (t.1 (Sum.inr (Sum.inr p))) := by
    rw [Finset.sum_comm]
    exact sum_up (fun p => Complex.normSq (t.1 (Sum.inr (Sum.inr p))))
  have h3 : ∑ a : Fin r, ∑ b : Fin r, (if a = b then t.2 a ^ 2 else 0) = ∑ a : Fin r, t.2 a ^ 2 := by
    simp
  rw [h1, h2, h3]
  ring
end blocks
theorem normLm (t : (CI k r → ℂ) × (Fin r → ℝ)) :
    ∑ i, ∑ j, Complex.normSq (Lm t i j) = 2 * ∑ c, Complex.normSq (t.1 c) + ∑ a, t.2 a ^ 2 := by
  rw [sum_pos]
  simp only [Fintype.sum_sum_type, posE_apply, pos, Fintype.sum_prod_type, Finset.sum_add_distrib]
  simp only [b_ee, b_ss, b_ws, b_es]
  simp only [Lm_ew, Lm_we, Lm_ww, Lm_se, Lm_sw, Complex.normSq_zero, Finset.sum_const_zero, cB]
  ring
def xsL (Z : Mx k r) : CI k r → ℂ
  | Sum.inl p => Z (eI k r p.1.1) (eI k r p.1.2)
  | Sum.inr (Sum.inl q) => Z (eI k r q.1) (wI k r q.2)
  | Sum.inr (Sum.inr p) => Z (eI k r p.1.1) (esI k r p.1.2)
def ssL (Z : Mx k r) : Fin r → ℝ := fun a => (Z (eI k r a) (esI k r a)).im
theorem Lm_read {Z : Mx k r} (hZ : Z ∈ lieN k r) : Lm (xsL Z, ssL Z) = Z := by
  have hF := hZ.1
  have adj : ∀ i j, Formalism.QuantumDeterminants.WeylGroupFacts.sgn k r i *
      star (Z (Formalism.QuantumDeterminants.WeylGroupFacts.tau k r j) (Formalism.QuantumDeterminants.WeylGroupFacts.tau k r i)) * Formalism.QuantumDeterminants.WeylGroupFacts.sgn k r j +
      Z i j = 0 := by
    intro i j
    have := congrFun (congrFun hZ.2 i) j
    rwa [Matrix.add_apply, adjH_apply, Matrix.zero_apply] at this
  ext i j
  obtain ⟨P, rfl⟩ := (posE k r).surjective i
  obtain ⟨Q, rfl⟩ := (posE k r).surjective j
  rcases P with a | c | a <;> rcases Q with b | c' | b <;>
    simp only [posE_apply, pos, Lm_ee, Lm_ew, Lm_es, Lm_we, Lm_ww, Lm_ws, Lm_se, Lm_sw, Lm_ss]
  · by_cases hab : a < b
    · rw [chart_matrix_upper _ hab]; rfl
    · rw [chart_matrix_lower _ (not_lt.1 hab)]
      have : b.val ≤ a.val := not_lt.1 hab
      exact (hF _ _ (by rw [dg_eI, dg_eI]; omega)).symm
  · rfl
  · unfold cK
    split_ifs with h1 h2
    · rfl
    · have := adj (eI k r a) (esI k r b)
      simp only [gtau_eI, gtau_esI, gsgn_eI, gsgn_esI, one_mul, mul_one] at this
      show -star (Z (eI k r b) (esI k r a)) = _
      linear_combination (-1 : ℂ) * this
    · have e : a = b := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      subst e
      have := adj (eI k r a) (esI k r a)
      simp only [gtau_eI, gtau_esI, gsgn_eI, gsgn_esI, one_mul, mul_one] at this
      have hre := congrArg Complex.re this
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
      apply Complex.ext
      · simp [ssL]; linarith
      · simp [ssL]
  · exact (hF _ _ (by rw [dg_wI, dg_eI]; have := b.isLt; omega)).symm
  · exact (hF _ _ (by rw [dg_wI, dg_wI]; omega)).symm
  · have := adj (wI k r c) (esI k r b)
    simp only [gtau_wI, gtau_esI, gsgn_wI, gsgn_esI, mul_one] at this
    show -(dD k c c * star (Z (eI k r b) (wI k r c))) = _
    linear_combination (-1 : ℂ) * this
  · exact (hF _ _ (by rw [dg_esI, dg_eI]; have := a.isLt; have := b.isLt; omega)).symm
  · exact (hF _ _ (by rw [dg_esI, dg_wI]; have := a.isLt; omega)).symm
  · by_cases hab : b < a
    · rw [chart_matrix_upper _ hab]
      have := adj (esI k r a) (esI k r b)
      simp only [gtau_esI, gsgn_esI, one_mul, mul_one] at this
      show -star (Z (eI k r b) (eI k r a)) = _
      linear_combination (-1 : ℂ) * this
    · rw [chart_matrix_lower _ (not_lt.1 hab), star_zero, neg_zero]
      have : a.val ≤ b.val := not_lt.1 hab
      exact (hF _ _ (by rw [dg_esI, dg_esI]; have := b.isLt; omega)).symm
theorem norm_RL_sq (X : Mx k r) :
    ‖Formalism.MainNotions.BridgeCSB.RL (k := k) (r := r) X‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (X i j) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Formalism.MainNotions.BridgeCSB.RL, Formalism.MainNotions.S.realifyFun, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring
def cw : J k r → ℝ := Sum.elim (fun _ => (Real.sqrt 2)⁻¹) (fun _ => 1)
theorem cw_ne (j : J k r) : cw j ≠ 0 := by
  rcases j with j | j <;> simp [cw]
def dL : (J k r → ℝ) →ₗ[ℝ] (J k r → ℝ) := Matrix.toLin' (Matrix.diagonal cw)
theorem dL_apply (y : J k r → ℝ) (j : J k r) : dL y j = cw j * y j := by
  simp [dL, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
theorem RL_LJ_mem (y : J k r → ℝ) : Formalism.MainNotions.BridgeCSB.RL (LJ y) ∈ Formalism.MainNotions.S.lieE (Nset k r) := by
  rw [Formalism.MainNotions.BridgeCSB.lieE_N]; exact ⟨LJ y, Lm_mem _, rfl⟩
def TL : (J k r → ℝ) →ₗ[ℝ] Formalism.MainNotions.S.lieE (Nset k r) :=
  (Formalism.MainNotions.BridgeCSB.RL ∘ₗ LJ).codRestrict _ RL_LJ_mem
def Psl : EuclideanSpace ℝ (J k r) →ₗ[ℝ] Formalism.MainNotions.S.lieE (Nset k r) :=
  TL ∘ₗ dL ∘ₗ (WithLp.linearEquiv 2 ℝ (J k r → ℝ)).toLinearMap
theorem norm_Psl (z : EuclideanSpace ℝ (J k r)) : ‖Psl z‖ = ‖z‖ := by
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set w : J k r → ℝ := WithLp.ofLp z with hw
  have hp : ∀ c, 2 * Complex.normSq ((toC (dL w)).1 c) =
      w (Sum.inl (Sum.inl c)) ^ 2 + w (Sum.inl (Sum.inr c)) ^ 2 := by
    intro c
    simp only [toC, dL_apply, cw, Sum.elim_inl, Complex.normSq_mk]
    linear_combination (2 * (w (Sum.inl (Sum.inl c)) ^ 2 + w (Sum.inl (Sum.inr c)) ^ 2)) * hs
  have hq : ∀ a, (toC (dL w)).2 a ^ 2 = w (Sum.inr a) ^ 2 := by
    intro a; simp [toC, dL_apply, cw]
  have h1 : ‖Psl z‖ ^ 2 = ‖z‖ ^ 2 := by
    change ‖Formalism.MainNotions.BridgeCSB.RL (k := k) (r := r) (Lm (toC (dL w)))‖ ^ 2 = _
    rw [norm_RL_sq, normLm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_sum_type (fun j : J k r => w j ^ 2),
      Fintype.sum_sum_type (fun j : CI k r ⊕ CI k r => w (Sum.inl j) ^ 2), ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_congr rfl (fun a _ => hq a)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
theorem Psl_injective : Function.Injective (Psl (k := k) (r := r)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have h := norm_Psl z
  rw [hz, norm_zero] at h
  exact norm_eq_zero.mp h.symm
theorem Psl_surjective : Function.Surjective (Psl (k := k) (r := r)) := by
  rintro ⟨v, hv⟩
  have hv' := hv
  rw [Formalism.MainNotions.BridgeCSB.lieE_N] at hv'
  obtain ⟨Z, hZ, rfl⟩ := hv'
  refine ⟨WithLp.toLp 2 (fun j => fromC (xsL Z, ssL Z) j / cw j), ?_⟩
  apply Subtype.ext
  change Formalism.MainNotions.BridgeCSB.RL (Lm (toC (dL (fun j => fromC (xsL Z, ssL Z) j / cw j)))) = _
  have e : dL (fun j => fromC (xsL (k := k) (r := r) Z, ssL Z) j / cw j) = fromC (xsL Z, ssL Z) := by
    funext j; rw [dL_apply, mul_div_cancel₀ _ (cw_ne j)]
  rw [e, toC_fromC, Lm_read hZ]
def Psi : EuclideanSpace ℝ (J k r) ≃ₗᵢ[ℝ] Formalism.MainNotions.S.lieE (Nset k r) :=
  { LinearEquiv.ofBijective Psl ⟨Psl_injective, Psl_surjective⟩ with norm_map' := norm_Psl }
end Formalism.L2.SG.Pf.NcReal.JX.EC


