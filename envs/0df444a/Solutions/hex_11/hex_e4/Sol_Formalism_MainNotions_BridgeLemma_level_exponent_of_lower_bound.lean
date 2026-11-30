-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.level_exponent_of_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:07.185133+00:00
-- url     : https://prove2.me/submissions/7ae61b40-3a15-4f0a-aeb1-bcb4f336c743

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b5.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaBoundOnBoundary
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Theorems.hex_d9.hex_3a.Thm_Formalism_MainNotions_BridgeLemma_beUU_eq
import Theorems.hex_37.hex_a5.Thm_P2M_RH_Formalism_MainNotions_BridgeLemma_cfg_aeff_b357f5486eca5b55
import Theorems.hex_5a.hex_0b.Thm_Formalism_MainNotions_BridgeLemma_cfg_prodb
import Theorems.hex_8e.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_deOf_ne
import Theorems.hex_5c.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_beta_le_X
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_05.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_sze_facts
import Theorems.hex_0f.hex_22.Thm_P2M_RH_Formalism_MainNotions_BridgeLemma_ka_pos_of_8f9ba49c83dc260b
import Theorems.hex_de.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_two_le_sqrt_k
import Theorems.hex_db.hex_89.Thm_Formalism_MainNotions_BridgeLemma_mem_cutI
import Theorems.hex_6f.hex_7d.Thm_Formalism_FourierDecayAlt_P_Sz7_prodb_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_93.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_cfg_ok
import Theorems.hex_e3.hex_d3.Thm_Formalism_MainNotions_BridgeLemma_cfg_small
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_8d.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_isWord_deOf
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT C3' C4 : ℝ} (h40 : 40 ≤ Cl)
    (hC : C3' + 3 ≤ C4) : LocalBesselAndTopKernel.LowerVolumeImpliesUpper D large₂ C0 C' Cl Cg cb Cu cT CT C3' C4 := by
  intro hh h2d u u' τ l hl1 hl2 hne d hd1 hd2
  obtain ⟨h5, hv, hg⟩ := sze_facts hh
  have hk5 := five_le_k D
  have hok := cfg_ok hh.1 hh.2.1 τ
  have hka0 := ka_pos_of hv
  have hg0 : 0 < gg D := by linarith
  obtain ⟨ed, hY⟩ := mem_cutI D τ l hl1 hl2 d hd1 hd2
  obtain ⟨hae, key⟩ := beta_le_X (cfgOf D τ) (deOf D u) (deOf D u') D.host.ka (gg D) (Tr D u) (Tr D u')
    (d - vOne D τ l) l hok (isWord_deOf D u) (isWord_deOf D u') hka0 hg0 (Tr_pos D u) (Tr_pos D u') hl1
    (by show l + 2 ≤ D.R.k; omega) (deOf_ne D u u' τ (h5 τ) l hl1 hl2 hne) hY
  rw [← beUU_eq D u u' τ (h5 τ), ed] at key
  have hvth := (cfg_small hh.2.1 h40 τ).hvth
  have hk1 : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hk0 : (0 : ℝ) < D.R.k := by linarith

  have hm1 : 1 ≤ D.R.m := le_trans (by norm_num) D.R.two_le_m
  have eka : D.host.ka ^ (-((D.R.m : ℝ) - 1)) = (D.host.ka ^ (D.R.m - 1))⁻¹ := by
    rw [Real.rpow_neg hka0.le, ← Real.rpow_natCast, Nat.cast_sub hm1]
    simp
  have low : ∀ w : D.what₂.Word,
      (gg D ^ D.R.m * (D.host.ka ^ (D.R.m - 1))⁻¹ * (cfgOf D τ).prodb / (cfgOf D τ).aeff) *
        (D.R.k : ℝ) ^ (-C3') ≤ Tcrit D w τ := by
    intro w
    have := h2d w τ
    rw [eka, ← cfg_prodb, ← cfg_aeff D w τ] at this
    calc _ = gg D ^ D.R.m * (D.host.ka ^ (D.R.m - 1))⁻¹ * (cfgOf D τ).prodb * (D.R.k : ℝ) ^ (-C3') /
          (cfgOf D τ).aeff := by ring
      _ ≤ _ := this
  have t1 := low u
  have t2 := low u'
  change gg D ^ D.R.m * beUU D D.host.ka u u' τ (d - vOne D τ l) ≤
    (gg D ^ D.R.m * (D.host.ka ^ (D.R.m - 1))⁻¹ * (cfgOf D τ).prodb / (cfgOf D τ).aeff) *
      ((Real.sqrt (Tr D u * Tr D u'))⁻¹ * Real.exp (cfgOf D τ).vth * 8 * 3.3 * Real.sqrt (D.R.k : ℝ) *
        Real.sqrt (14 / 5) * Real.sqrt (d / (D.s.Del : ℝ))) at key
  have hX0 : 0 ≤ gg D ^ D.R.m * (D.host.ka ^ (D.R.m - 1))⁻¹ * (cfgOf D τ).prodb / (cfgOf D τ).aeff := by
    have := P.Sz7.prodb_pos _ hok
    positivity
  generalize gg D ^ D.R.m * (D.host.ka ^ (D.R.m - 1))⁻¹ * (cfgOf D τ).prodb / (cfgOf D τ).aeff = X at *
  refine le_trans key ?_
  unfold tV
  have hkn : 0 < (D.R.k : ℝ) ^ (-C3') := Real.rpow_pos_of_pos hk0 _
  have hXk : 0 ≤ X * (D.R.k : ℝ) ^ (-C3') := mul_nonneg hX0 hkn.le
  have hR : X * (D.R.k : ℝ) ^ (-C3') ≤ Real.sqrt (Tcrit D u τ * Tcrit D u' τ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul t1 t2 hXk (hXk.trans t1)
  rw [Real.sqrt_div (mul_nonneg (hXk.trans t1) (hXk.trans t2))]
  have hS : 0 < Real.sqrt (Tr D u * Tr D u') := Real.sqrt_pos.mpr (mul_pos (Tr_pos D u) (Tr_pos D u'))
  have hX' : X ≤ Real.sqrt (Tcrit D u τ * Tcrit D u' τ) * (D.R.k : ℝ) ^ C3' := by
    have e : (D.R.k : ℝ) ^ (-C3') * (D.R.k : ℝ) ^ C3' = 1 := by
      rw [← Real.rpow_add hk0]; simp
    calc X = X * (D.R.k : ℝ) ^ (-C3') * (D.R.k : ℝ) ^ C3' := by rw [mul_assoc, e, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hR (Real.rpow_pos_of_pos hk0 _).le
  have hR0 := Real.sqrt_nonneg (Tcrit D u τ * Tcrit D u' τ)
  generalize Real.sqrt (Tcrit D u τ * Tcrit D u' τ) = R at *
  generalize Real.sqrt (Tr D u * Tr D u') = S at *
  have hsd := Real.sqrt_nonneg (d / (D.s.Del : ℝ))
  generalize Real.sqrt (d / (D.s.Del : ℝ)) = sd at *

  have hexp : Real.exp (cfgOf D τ).vth ≤ 10 / 9 := by
    calc Real.exp (cfgOf D τ).vth ≤ Real.exp (1 / 10) := Real.exp_le_exp.2 hvth
      _ ≤ 1 / (1 - 1 / 10) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = 10 / 9 := by norm_num
  have hexp0 := Real.exp_pos (cfgOf D τ).vth
  generalize Real.exp (cfgOf D τ).vth = eth at *
  have h145 : Real.sqrt (14 / 5 : ℝ) ≤ 1.7 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1450 := Real.sqrt_nonneg (14 / 5 : ℝ)
  generalize Real.sqrt (14 / 5 : ℝ) = s145 at *
  have hs2 := two_le_sqrt_k D
  have hss : Real.sqrt (D.R.k : ℝ) * Real.sqrt (D.R.k : ℝ) = D.R.k := Real.mul_self_sqrt hk0.le
  have hk5' : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk5
  have hpow : (D.R.k : ℝ) ^ C3' * (D.R.k : ℝ) ^ 3 ≤ (D.R.k : ℝ) ^ C4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hk0]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by push_cast; linarith)
  have hkC := Real.rpow_pos_of_pos hk0 C3'
  generalize (D.R.k : ℝ) ^ C3' = kC at *
  generalize (D.R.k : ℝ) ^ C4 = kC4 at *
  generalize Real.sqrt (D.R.k : ℝ) = sk at *
  generalize (D.R.k : ℝ) = kk at *
  have hconst : eth * 8 * 3.3 * s145 ≤ 50 := by
    have : eth * s145 ≤ 10 / 9 * 1.7 := mul_le_mul hexp h145 h1450 (by norm_num)
    nlinarith
  have hsk3 : 50 * sk ≤ kk ^ 3 := by
    have : kk ^ 3 = kk * kk * (sk * sk) := by rw [hss]; ring
    rw [this]
    have h25 : 25 ≤ kk * kk := by nlinarith
    have : 2 * sk ≤ sk * sk := by nlinarith
    nlinarith
  have hK : eth * 8 * 3.3 * sk * s145 ≤ kk ^ 3 := by
    calc eth * 8 * 3.3 * sk * s145 = (eth * 8 * 3.3 * s145) * sk := by ring
      _ ≤ 50 * sk := mul_le_mul_of_nonneg_right hconst (by linarith)
      _ ≤ kk ^ 3 := hsk3
  have hK0 : 0 ≤ eth * 8 * 3.3 * sk * s145 := by positivity
  calc X * (S⁻¹ * eth * 8 * 3.3 * sk * s145 * sd)
      = X * ((eth * 8 * 3.3 * sk * s145) * (S⁻¹ * sd)) := by ring
    _ ≤ (R * kC) * (kk ^ 3 * (S⁻¹ * sd)) :=
        mul_le_mul hX' (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity) (by positivity)
    _ = (kC * kk ^ 3) * (R * S⁻¹ * sd) := by ring
    _ ≤ kC4 * (R * S⁻¹ * sd) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = R / S * kC4 * sd := by rw [div_eq_mul_inv]; ring
end Formalism.MainNotions.BridgeLemma
