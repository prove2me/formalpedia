-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.decayProp_of_l2AbsDecay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:12:44.440007+00:00
-- url     : https://prove2.me/submissions/8522c559-a1ae-4497-9041-0cfd4363486e

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_10.hex_91.Thm_Formalism_MainNotions_BridgeLemma_one_le_size_volume
import Theorems.hex_fe.hex_35.Thm_Formalism_MainNotions_BridgeLemma_one_le_loss_factor
import Theorems.hex_c3.hex_e6.Thm_Formalism_MainNotions_BridgeLemma_local_loss_mono_constant
import Theorems.hex_2c.hex_89.Thm_Formalism_MainNotions_BridgeLemma_loss_volume_nonneg
import Theorems.hex_27.hex_ad.Thm_Formalism_MainNotions_BridgeLemma_loss_volume_mono_constant
import Theorems.hex_47.hex_9c.Thm_Formalism_MainNotions_BridgeLemma_minor_power_le_loss
import Theorems.hex_64.hex_d1.Thm_Formalism_MainNotions_BridgeLemma_hs_norm_sq_nonneg
import Theorems.hex_24.hex_4a.Thm_Formalism_MainNotions_BridgeLemma_hs_norm_sq_le_rank_mul_norm
import Theorems.hex_9a.hex_09.Thm_Formalism_MainNotions_BridgeLemma_exp_one_mul_pi_lt_nine
import Theorems.hex_8d.hex_cd.Thm_Formalism_MainNotions_BridgeLemma_numerical_bound_first_case
import Theorems.hex_02.hex_65.Thm_Formalism_MainNotions_BridgeLemma_product_le_enlarged_losses
import Theorems.hex_e3.hex_0f.Thm_Formalism_MainNotions_BridgeLemma_numerical_bound_second_case
import Theorems.hex_2c.hex_91.Thm_Formalism_MainNotions_BridgeLemma_numericVolume_bound_ii
import Theorems.hex_8f.hex_8a.Thm_Formalism_MainNotions_BridgeLemma_rank_eq_two_mul_add_two
import Theorems.hex_7a.hex_e0.Thm_Formalism_MainNotions_BridgeLemma_rank_lower_bound
import Theorems.hex_fe.hex_e3.Thm_Formalism_MainNotions_BridgeLemma_one_le_scale_base_local
import Theorems.hex_23.hex_aa.Thm_Formalism_MainNotions_BridgeLemma_level_rpow_neg_rank_eq
import Theorems.hex_70.hex_2f.Thm_Formalism_MainNotions_BridgeLemma_local_volume_eq_weight
import Theorems.hex_70.hex_cc.Thm_Formalism_MainNotions_BridgeLemma_hyperbolic_parameters_of_minor
import Theorems.hex_5a.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_le_of_exp_pi_mul_le
import Theorems.hex_0d.hex_5b.Thm_Formalism_MainNotions_BridgeLemma_exponent_le_constant_mul
import Theorems.hex_fc.hex_58.Thm_Formalism_MainNotions_BridgeLemma_scaled_div_le_of_mul
import Theorems.hex_c8.hex_5f.Thm_Formalism_MainNotions_BridgeLemma_mul_div_le_of_scaled
import Theorems.hex_aa.hex_f3.Thm_Formalism_MainNotions_BridgeLemma_mul_div_le_of_scaled_four
import Theorems.hex_61.hex_4c.Thm_Formalism_MainNotions_BridgeLemma_mul_div_le_of_scaled_three
import Theorems.hex_93.hex_04.Thm_Formalism_MainNotions_BridgeLemma_div_le_of_le_mul_alt
import Theorems.hex_5c.hex_f7.Thm_Formalism_MainNotions_BridgeLemma_div_sq_le_mul_div_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_98.hex_2a.Thm_Formalism_MainNotions_BridgeLemma_cell_G_pos
import Theorems.hex_4a.hex_ea.Thm_Formalism_MainNotions_BridgeLemma_cell_mem_blockEnds
import Theorems.hex_55.hex_f7.Thm_Formalism_MainNotions_BridgeLemma_cell_ne_of_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 A C1 Cpr Ca C Ch δ : ℝ)
    (h2 : 2 ≤ Ca) (hCaC : Ca ≤ C) (hCk : C ≤ D.R.k) (hδ : (D.R.rS : ℝ) + 2 ≤ δ * D.R.k)
    (hA : 6 * Real.exp 1 * Real.pi * A ≤ C)
    (h5 : VanishingOnXAndXPlusBranching.adm5 D large₂ C' Cl Cg cb Cu cT CT C0)
    (hL2 : HilbertSchmidtBoundWithSizeDecay D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cpr Ca Ch)
    (hABS : AbsWithSizeDecay D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cpr Ca Ch) :
    VanishingOnXAndXPlusBranching.division_rows_rational_lattice D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cpr C Ch δ := by
  intro τ w w' hTT θ hθ W hW S hS hdeg γ p hRel θ' hθ' νR hνR hH q hq
  have hL2' := hL2 τ w w' hTT θ hθ W hW S hS hdeg γ p hRel θ' hθ' νR hνR hH q hq
  have hABS' := hABS τ w w' hTT θ hθ W hW S hS hdeg γ p hRel θ' hθ' νR hνR hH q hq
  obtain ⟨hH0, hStand, hTA, -⟩ := hH
  have hlow := h5 hH0 w' τ
  obtain ⟨_, _, hmf, hfk, _, _, _, _, _, _, _, hg1, _, hg2, _, _, _, _, hv, -⟩ := hH0.1
  obtain ⟨_, _, hz, hz', hTz, hTz', -⟩ := hW
  have hr : 1 ≤ D.R.rS := hStand.1
  have hk := rank_lower_bound D
  have hb := one_le_scale_base_local large₂
  have hm := rank_eq_two_mul_add_two D
  have hm0 : 0 < D.R.m := by omega
  have hk0 : (0 : ℝ) < D.R.k := by exact_mod_cast (by omega : 0 < D.R.k)
  have hv0 : 0 < D.host.v := lt_of_lt_of_le one_pos hv
  have hT : 0 < Tr D w := by unfold Tr; exact_mod_cast hTT.1.pos
  have hT' : 0 < Tr D w' := by unfold Tr; exact_mod_cast hTT.2.1.pos
  have hG : 0 < Gf D.R.k D.R.rS W.z W.z' γ := cell_G_pos D hRel hz hz' (hTz ▸ hT) (hTz' ▸ hT')
  have hkb : (1 : ℝ) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := by
    have : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (by omega : 1 ≤ D.R.k)
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le this hb)
  have hg : 1 ≤ gg D := by
    unfold gg
    exact one_le_mul_of_one_le_of_one_le (hkb.trans hg1) (hkb.trans hg2)
  have hg0 : 0 < gg D := lt_of_lt_of_le one_pos hg
  have hkπ : Real.exp 1 * Real.pi ≤ D.R.k := by
    have h256 : 256 ≤ D.R.k := by
      have h4 : 4 ≤ D.R.m := by omega
      have : 4 ^ 4 ≤ D.R.m ^ 4 := Nat.pow_le_pow_left h4 4
      omega
    have h256' : (256 : ℝ) ≤ D.R.k := by exact_mod_cast h256
    exact le_trans (le_trans exp_one_mul_pi_lt_nine.le (by norm_num)) h256'
  have hCa : 0 < Ca := lt_of_lt_of_le two_pos h2
  have hTc : 0 < Tcrit D w' τ := by
    have h1 : 0 < gg D ^ (-(D.R.m : ℝ)) * Tcrit D w' τ := lt_of_lt_of_le (by positivity) hlow
    exact (pos_iff_pos_of_mul_pos h1).1 (Real.rpow_pos_of_pos hg0 _)
  have ht : 0 < tvPr D τ w' := by unfold tvPr; positivity
  have hlow' : (D.R.k : ℝ) ^ (3 * D.R.rS) ≤ (gg D)⁻¹ ^ (2 * D.R.rS + 2) * Tr D w' * tvPr D τ w' := by
    rw [← level_rpow_neg_rank_eq D hg0, mul_assoc]
    unfold tvPr
    rw [mul_div_cancel₀ _ hT'.ne']
    exact hlow
  have hall : ∀ l ∈ ptBlockEnds p, DminN W.z W.z' γ l ≠ 0 := fun l hl => cell_ne_of_mem D hRel l hl
  have hla0 := loss_volume_nonneg large₂.sc.b D.R.m W.z W.z' γ p hb Ca hG
  have hlac := loss_volume_mono_constant large₂.sc.b D.R.m W.z W.z' γ p hb hm0 hCa hCaC hG
  have hpa := one_le_loss_factor large₂.sc.b D.R.m W.z W.z' γ p hb hCa.le
  have hpac := local_loss_mono_constant large₂.sc.b D.R.m W.z W.z' γ p hb hCa.le hCaC
  have hhs := hs_norm_sq_nonneg (S.J νR γ)
  have hrank := hs_norm_sq_le_rank_mul_norm (S.J νR γ)
  have hTA' : Tr D w' / Tr D w ≤ A := hTA
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hTA'
  have hAC : A ≤ C := le_of_exp_pi_mul_le A C hA0 hA
  have hC0 : 0 ≤ C := hA0.le.trans hAC

  have hSz : 1 ≤ sizeV (scalePowQuadraticExponent D large₂ Ch) W.z W.z' γ := one_le_size_volume _ _ _ _
  obtain ⟨s, hsdef⟩ : ∃ s, s = sizeV (scalePowQuadraticExponent D large₂ Ch) W.z W.z' γ ^ (-((q : ℝ) / ((D.R.rS : ℝ) + 1))) := ⟨_, rfl⟩
  have hs0 : 0 < s := hsdef ▸ Real.rpow_pos_of_pos (by linarith) _
  have hs2 : sizeV (scalePowQuadraticExponent D large₂ Ch) W.z W.z' γ ^ (-(2 * (q : ℝ) / ((D.R.rS : ℝ) + 1))) = s ^ 2 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  rw [hs2] at hL2'
  rw [← hsdef] at hABS'
  rw [hs2, ← hsdef]
  refine ⟨?_, ?_, ?_⟩
  ·
    exact hL2'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlac (by positivity)) (by positivity))
  ·
    intro hD
    refine (hABS' hD).trans ?_
    have hq1 : (Ca / (D.R.k * D.host.v)) ^ (D.R.rS * (D.R.k - 2 - D.R.rS)) ≤
        (C / (D.R.k * D.host.v)) ^ (D.R.rS * (D.R.k - 2 - D.R.rS)) :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hCaC (by positivity)) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hpac hq1 (by positivity) (by linarith)) (by positivity)) hs0.le

  rw [local_volume_eq_weight D w _ hg0, ← inv_pow] at hL2'
  rw [local_volume_eq_weight D w _ hg0, ← inv_pow, ← inv_pow]
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ W.Wp) with hd0 | hd0
  · have hlc := hla0.trans hlac
    rw [hd0]
    simp only [Nat.cast_zero, div_zero]
    have hamp : 0 ≤ ampMinF D C δ τ w w' W.z W.z' γ := by
      unfold ampMinF
      split_ifs
      · exact zero_le_one
      · refine le_min zero_le_one ?_
        unfold nuV
        positivity
    exact ⟨by positivity, by positivity⟩
  have hdim : (0 : ℝ) < Module.finrank ℂ W.Wp := by exact_mod_cast hd0
  have hL2s := scaled_div_le_of_mul _ _ _ _ s hs0 hL2'
  have hhs' : 0 ≤ hsNormSq (S.J νR γ) / s ^ 2 := by positivity
  by_cases hD : DminN W.z W.z' γ D.R.rS = 0
  · have e1 : ampMinF D C δ τ w w' W.z W.z' γ = 1 := by unfold ampMinF; rw [if_pos hD]
    have e2 : chRatio (Tr D w) (Tr D w') W.z W.z' γ = 1 := by unfold chRatio; rw [if_pos hD]
    rw [e1, e2, one_pow, one_pow, mul_one, mul_one]
    refine ⟨mul_div_le_of_scaled _ _ _ _ s hs0 (hL2s.trans (product_le_enlarged_losses _ _ _ _ _ hla0 hlac hpa hpac (by positivity))), ?_⟩
    exact mul_div_le_of_scaled_three _ _ _ _ _ s hs0
      (numericVolume_bound_ii D.R.k D.R.rS C A _ _ _ _ _ _ _ _ _ _ _ _ hr (by omega) hAC hG hT hT' hg hv0 ht hla0 hlac
        hpa hpac hhs' hdim hTA' hlow' hL2s)
  · have hDr : 0 < ‖DminN W.z W.z' γ D.R.rS‖ := norm_pos_iff.2 hD
    have hmem : D.R.rS ∈ ptBlockEnds p := cell_mem_blockEnds D hRel D.R.rS hr (by omega) hD
    have hDl : ‖DminN W.z W.z' γ D.R.rS‖ ^ (2 * D.R.rS + 4) ≤ lossV large₂.sc.b Ca D.R.m W.z W.z' γ p := by
      refine minor_power_le_loss large₂.sc.b D.R.m W.z W.z' γ p hb hCa.le hG hall D.R.rS hmem _ ?_
      have hmr : (D.R.m : ℝ) = 2 * (D.R.rS : ℝ) + 2 := by exact_mod_cast hm
      push_cast
      exact exponent_le_constant_mul _ _ Ca hmr (Nat.cast_nonneg _) h2
    have hABS'' := hABS' hD
    rw [← inv_pow] at hABS''
    have hABSs := div_le_of_le_mul_alt _ _ s hs0 hABS''
    have hranks := div_sq_le_mul_div_sq _ _ _ s hs0 hrank
    have hJ' : 0 ≤ ‖S.J νR γ‖ / s := by positivity
    have e1 : ampMinF D C δ τ w w' W.z W.z' γ =
        min 1 (Gf D.R.k D.R.rS W.z W.z' γ / (Tr D w * ‖DminN W.z W.z' γ D.R.rS‖ ^ 2) * tvPr D τ w' *
          (gg D)⁻¹ ^ (2 * D.R.rS + 2) * (C / D.R.k) ^ (2 * (D.R.rS : ℝ) * (1 - δ))) := by
      unfold ampMinF nuV; rw [if_neg hD, level_rpow_neg_rank_eq D hg0]
    have e2 : chRatio (Tr D w) (Tr D w') W.z W.z' γ =
        (1 + chV (Tr D w) (Tr D w') W.z W.z' γ) / shV (Tr D w) (Tr D w') W.z W.z' γ := by
      unfold chRatio; rw [if_neg hD]
    obtain ⟨hsh, hch, hcs, hGs⟩ := hyperbolic_parameters_of_minor (Tr D w) (Tr D w') W.z W.z' γ hT hT' hTz hTz' hD hG
    rw [e1, e2]
    refine ⟨?_, ?_⟩
    · exact mul_div_le_of_scaled _ _ _ _ s hs0
        (numerical_bound_first_case D.R.k D.R.rS Ca C δ _ _ _ _ _ _ _ _ _ _ _ (‖S.J νR γ‖ / s) _ (by omega) hkπ hCa hCaC hCk hδ hG hT hg0 hv ht
          hDr hlac hpa hpac hhs' hJ' hdim hDl hL2s hABSs hranks)
    · exact mul_div_le_of_scaled_four _ _ _ _ _ _ s hs0
        (numerical_bound_second_case D.R.k D.R.rS Ca C A _ _ _ _ _ _ _ _ _ _ _ _ _ _ (‖S.J νR γ‖ / s) _ hr hk hCa hCaC hCk hA hG hT hT' hg hv ht
          hDr hlac hpa hpac hhs' hJ' hdim hDl hsh hch hcs hGs hTA' hlow' hL2s hABSs hranks)
end Formalism.MainNotions.BridgeLemma
