-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.count_at_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:02.842766+00:00
-- url     : https://prove2.me/submissions/60b0ab54-1aaf-4fa7-addf-4754bc66f073

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3a.hex_12.Thm_Formalism_MainNotions_GlobalTheoryTheory_jnt_logXu
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (D : D7) (L : SizeData₂ D) (C0 C Δ : ℝ)
    (h5c : StandardLattice.TorusPairsWithVariant D L.sc C0 C) (h5v : StandardLattice.VandermondeVariationBound D L.sc C0 C)
    (hB : StandardLattice.DataB D L.sc C0 Δ (fun j ρ => wj D (j + 1) ρ))
    (hDu : StandardLattice.FactDuStar D) (hDs : StandardLattice.FactDstar D)
    (hΓ : ∀ u, Real.log (D.mem u).A.GamP / ((D.R.f : ℝ) * D.R.k) ≤ 1) :
    Lnk.Count_at L (max C 0 + 2) := by
  have hv : Real.pi ≤ D.host.v := hB.1
  have hx := L.sc.one_lt_alt
  have hk3 : (3 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : 3 ≤ D.R.k)
  have hf1 : (1 : ℝ) ≤ D.R.f := by
    have : 1 ≤ D.R.f := by
      unfold Ranks.f Ranks.n
      have := D.R.toFrame.ord_pos
      omega
    exact_mod_cast this
  have hfk : 1 ≤ (D.R.f : ℝ) * D.R.k := by nlinarith
  have hfk0 : 0 < (D.R.f : ℝ) * D.R.k := by linarith
  have hm0 : 0 ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  have hL1 : 1 ≤ L.sc.L := Real.one_le_rpow hx.le L.sc.eps_pos.le
  have hLa : L.sc.L ≤ L.La := by
    have hrd : D.host.rdE = 2 * D.host.v := by unfold Host.v; ring
    have hrd1 : 1 ≤ D.host.rdE := by rw [hrd]; linarith [Real.pi_gt_three]
    have he : 0 < Real.exp L.sc.L := Real.exp_pos _
    have h1 : Real.exp L.sc.L ≤ L.sc.x * Real.exp L.sc.L * D.host.rdE := by
      have h2 : Real.exp L.sc.L ≤ L.sc.x * Real.exp L.sc.L := by nlinarith
      nlinarith
    have h3 := Real.log_le_log he h1
    rw [Real.log_exp] at h3
    exact h3
  have hlogk : 1 ≤ Real.log D.R.k := by
    have h1 : Real.exp 1 ≤ (D.R.k : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hCm : C ≤ max C 0 := le_max_left _ _
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hXpos : ∀ u, 0 < (D.mem u).A.Xu := fun u =>
    Real.rpow_pos_of_pos (div_pos (D.mem u).A.Dstar_pos (by exact_mod_cast (D.mem u).A.duStar_pos)) _
  have hexp : ∀ u, Real.exp (StandardLattice.logXuD D u) = (D.mem u).A.Xu := fun u => by
    rw [← jnt_logXu D hDu hDs u, Real.exp_log (hXpos u)]
  have hGpos : ∀ u, 0 < (D.mem u).A.GamP := fun u => lt_trans one_pos (D.mem u).A.one_lt_gammaP
  have hTs : ∀ u, (D.mem u).A.Tstar =
      (D.mem u).A.Xu * (D.mem u).A.GamP ^ (-(2 : ℝ) / ((D.R.f : ℝ) * D.R.k)) := fun u => rfl
  have hTspos : ∀ u, 0 < (D.mem u).A.Tstar := fun u => by
    rw [hTs]; exact mul_pos (hXpos u) (Real.rpow_pos_of_pos (hGpos u) _)
  have hlogTs : ∀ u, Real.log (D.mem u).A.Tstar = StandardLattice.logXuD D u +
      -(2 : ℝ) / ((D.R.f : ℝ) * D.R.k) * Real.log (D.mem u).A.GamP := fun u => by
    rw [hTs, Real.log_mul (hXpos u).ne' (Real.rpow_pos_of_pos (hGpos u) _).ne',
      Real.log_rpow (hGpos u), jnt_logXu D hDu hDs u]
  have hwin : ∀ u, Real.log (D.mem u).A.Tstar ≤ Real.log ((D.mem u).A.T : ℝ) ∧
      Real.log ((D.mem u).A.T : ℝ) ≤ Real.log (D.mem u).A.Tstar + 1 := fun u => by
    obtain ⟨h1, h2⟩ := D.T_win u
    have hT : 0 < ((D.mem u).A.T : ℝ) := lt_of_lt_of_le (hTspos u) h1
    refine ⟨Real.log_le_log (hTspos u) h1, ?_⟩
    have h3 := Real.log_le_log hT h2
    have h4 : 0 < 1 + 1 / ((D.R.f : ℝ) * D.R.k) := by positivity
    rw [Real.log_mul h4.ne' (hTspos u).ne'] at h3
    have h5 : Real.log (1 + 1 / ((D.R.f : ℝ) * D.R.k)) ≤ 1 := by
      have h6 := Real.log_le_sub_one_of_pos h4
      have h7 : 1 / ((D.R.f : ℝ) * D.R.k) ≤ 1 := by
        rw [div_le_one hfk0]; exact hfk
      linarith
    linarith
  intro u
  obtain ⟨hw1, hw2⟩ := D.T_win u
  obtain ⟨-, hup, hlow⟩ := h5c Δ _ hB (D.mem u).A.GamP (D.mem u).A.one_lt_gammaP.le u
    (by rw [hexp]; exact hw1)
    (by rw [hexp]; calc _ ≤ _ := hw2
          _ = _ := by rw [hTs]; ring)
  refine ⟨?_, ?_, ?_⟩
  · unfold StandardLattice.lowB at hlow
    rw [Fin.sum_univ_two] at hlow
    have hIcc : SizeData₂.lifts D = Finset.Ico (0 + 1) (D.R.m + 1) := by
      unfold SizeData₂.lifts
      ext j
      simp
    have hg0 : ((D.host.g 0 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (D.host.g_prime 0).ne_zero
    have hg1 : ((D.host.g 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (D.host.g_prime 1).ne_zero
    rw [hIcc, ← Finset.sum_Ico_add' (fun j => (1 / (D.R.f : ℝ)) *
      ∑ τ : D.what₂.Tau, Real.log (wj D j τ * D.host.v / Real.pi)) 0 D.R.m 1, ← Finset.range_eq_Ico]
    unfold Lnk.lgG
    rw [Real.log_mul hg0 hg1]
    have hk0 : (0 : ℝ) < D.R.k := by linarith
    have hA : L.sc.L + (D.R.m : ℝ) ^ 2 * L.sc.L / D.R.k ≤ L.La + (D.R.m : ℝ) ^ 2 * L.La / D.R.k := by
      have : (D.R.m : ℝ) ^ 2 * L.sc.L / D.R.k ≤ (D.R.m : ℝ) ^ 2 * L.La / D.R.k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLa (by positivity)) hk0.le
      linarith
    have hA0 : 0 ≤ L.sc.L + (D.R.m : ℝ) ^ 2 * L.sc.L / D.R.k := by positivity
    have hA1 : L.La ≤ L.La + (D.R.m : ℝ) ^ 2 * L.La / D.R.k := by
      have : 0 ≤ (D.R.m : ℝ) ^ 2 * L.La / D.R.k :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) hk0.le
      linarith
    have h1 : C * (L.sc.L + (D.R.m : ℝ) ^ 2 * L.sc.L / D.R.k) ≤
        max C 0 * (L.La + (D.R.m : ℝ) ^ 2 * L.La / D.R.k) :=
      (mul_le_mul_of_nonneg_right hCm hA0).trans (mul_le_mul_of_nonneg_left hA hC0)
    have h2 : 2 * Real.log (D.mem u).A.GamP / ((D.R.f : ℝ) * D.R.k) ≤ 2 := by
      have := hΓ u
      rw [mul_div_assoc]
      linarith
    have h3 : (max C 0 + 2) * (L.La + (D.R.m : ℝ) ^ 2 * L.La / D.R.k) =
        max C 0 * (L.La + (D.R.m : ℝ) ^ 2 * L.La / D.R.k) +
          2 * (L.La + (D.R.m : ℝ) ^ 2 * L.La / D.R.k) := by ring
    rw [h3]
    linarith
  · have hmL : 0 ≤ (D.R.m : ℝ) * L.sc.L := by positivity
    calc Real.log ((D.mem u).A.T : ℝ) ≤ C * D.R.m * L.sc.L := hup
      _ = C * ((D.R.m : ℝ) * L.sc.L) := by ring
      _ ≤ (max C 0 + 2) * ((D.R.m : ℝ) * L.sc.L) := mul_le_mul_of_nonneg_right (by linarith) hmL
      _ = (max C 0 + 2) * D.R.m * L.sc.L := by ring
  · intro u'
    have hvv := (h5v Δ _ hB).2 u u'
    have hG : (D.mem u).A.GamP = (D.mem u').A.GamP := (D.GamP_eq u).trans (D.GamP_eq u').symm
    obtain ⟨a1, a2⟩ := hwin u
    obtain ⟨b1, b2⟩ := hwin u'
    rw [hlogTs] at a1 a2 b1 b2
    rw [hG] at a1 a2
    obtain ⟨c1, c2⟩ := abs_le.mp hvv
    have h1 : C * Real.log D.R.k ≤ max C 0 * Real.log D.R.k :=
      mul_le_mul_of_nonneg_right hCm (by linarith)
    have h3 : (max C 0 + 2) * Real.log D.R.k = max C 0 * Real.log D.R.k + 2 * Real.log D.R.k := by ring
    rw [h3, abs_le]
    constructor <;> linarith
end Formalism.MainNotions.GlobalTheoryTheory
