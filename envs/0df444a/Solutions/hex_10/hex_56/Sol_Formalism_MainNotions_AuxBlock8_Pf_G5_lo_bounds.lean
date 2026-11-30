-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.lo_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:56.405508+00:00
-- url     : https://prove2.me/submissions/ae733c2b-5a76-46a6-894f-5ad8e2d9e58e

import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
import Theorems.hex_c3.hex_10.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_logx_nonneg
import Theorems.hex_65.hex_5e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_La_nonneg
import Theorems.hex_4b.hex_d2.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_p0_pos
import Theorems.hex_ae.hex_45.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_third_constant_nonneg
import Theorems.hex_cf.hex_9e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_prime_rpow_neg_level_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_49.hex_12.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_k_ge
import Theorems.hex_21.hex_58.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_mem_prB
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_7d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_b__nonneg_2c11c2965f91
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (K : Consts) (hK : 0 ≤ K.La) (L : SizeData₂ D) (C bo : ℝ) (hC : 0 ≤ C) (hbo : 0 ≤ bo) (p : ℕ) (hp : p.Prime)
    (hc0 : IsResidueClassZero D p) :
    0 ≤ lo K L C bo p ∧
    Real.log p * lo K L C bo p ≤ c1 L C + (if p ∈ prB (L.sc.p0 D.R.k) then Real.log p else 0) * c2 L C +
      (if p ∈ prB L.sc.X' then Real.log p else 0) * c3 L C bo +
      (if p ∈ prB L.sc.X' then Real.log p / p else 0) * c4 K L C := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hl : 0 < Real.log p := Real.log_pos hp1
  have hk := k_ge D
  have hk0 : (0 : ℝ) < D.R.k := by linarith
  have hx := sc_x_pos L.sc
  have ha := sc_one_lt_a L.sc
  have ha0 : 0 < L.sc.a := by linarith
  have hlx := logx_nonneg L.sc
  have hLa := La_nonneg K hK L.sc
  have hP0 := p0_pos D L.sc
  have hc3 := third_constant_nonneg L C bo hC hbo
  have hb' := sc_b'_nonneg L.sc
  have hcG : 0 ≤ cG L := by unfold cG; have := L.Sc_pos; linarith
  have hη := L.etaSz_pos
  have hlg : 0 ≤ Real.logb p (2 * L.sc.a) := Real.logb_nonneg hp1 (by linarith)
  have hcp0 : 0 ≤ C * (cG L + L.etaSz) * Real.logb p (2 * L.sc.a) :=
    mul_nonneg (mul_nonneg hC (by linarith)) hlg
  have hcp : Real.log p * (C * (cG L + L.etaSz) * Real.logb p (2 * L.sc.a)) = c1 L C := by
    unfold c1 Real.logb
    field_simp
  have hu : 0 ≤ C * Real.log L.sc.x := mul_nonneg hC hlx
  have hr : 0 ≤ C * (rG L.sc : ℝ) * L.sc.b' * Real.log L.sc.x :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) hb') hlx
  have hY : 0 < ((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4 := by positivity
  have hPL := prime_rpow_neg_level_le D L.sc p hp
  have hPL0 : 0 ≤ (p : ℝ) ^ (-(L1 D L.sc p : ℝ)) := Real.rpow_nonneg hp0.le _
  have hc2 : 0 ≤ c2 L C := by
    unfold c2
    have : 0 ≤ C * Real.log L.sc.x * (L.sc.a * ((((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4)⁻¹)) :=
      mul_nonneg hu (mul_nonneg ha0.le (inv_nonneg.2 hY.le))
    linarith
  have hc4a : 0 ≤ C * Real.log L.sc.x * (La K L.sc * L.sc.a / D.R.k) :=
    mul_nonneg hu (div_nonneg (mul_nonneg hLa ha0.le) hk0.le)
  have hc4b : 0 ≤ C * Real.log L.sc.x * (L.sc.a / L.sc.p0 D.R.k) := mul_nonneg hu (div_nonneg ha0.le hP0.le)
  have hc4 : c4 K L C = C * Real.log L.sc.x * (La K L.sc * L.sc.a / D.R.k) +
      C * Real.log L.sc.x * (L.sc.a / L.sc.p0 D.R.k) := by unfold c4; ring
  have hlp : 0 ≤ Real.log p / p := div_nonneg hl.le hp0.le
  have hLaT : Real.log p * (C * Real.log L.sc.x * (La K L.sc * L.sc.a / ((p : ℝ) * D.R.k))) =
      Real.log p / p * (C * Real.log L.sc.x * (La K L.sc * L.sc.a / D.R.k)) := by
    field_simp
  have hLaT0 : 0 ≤ C * Real.log L.sc.x * (La K L.sc * L.sc.a / ((p : ℝ) * D.R.k)) :=
    mul_nonneg hu (div_nonneg (mul_nonneg hLa ha0.le) (by positivity))
  by_cases h1 : (p : ℝ) < L.sc.p0 D.R.k
  · have m1 : p ∈ prB (L.sc.p0 D.R.k) := mem_prB.2 ⟨hp, h1⟩
    by_cases h2 : (p : ℝ) < L.sc.X'
    · have m2 : p ∈ prB L.sc.X' := mem_prB.2 ⟨hp, h2⟩
      have e : lo K L C bo p = C * (cG L + L.etaSz) * Real.logb p (2 * L.sc.a) +
          C * (rG L.sc : ℝ) * L.sc.b' * Real.log L.sc.x +
          C * Real.log L.sc.x * (La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) + L.sc.a * (p : ℝ) ^ (-(L1 D L.sc p : ℝ))) := by
        unfold lo
        simp only [if_pos hc0, if_pos h1, if_pos (And.intro hc0 h2)]
      have t1 : C * Real.log L.sc.x * (L.sc.a * (p : ℝ) ^ (-(L1 D L.sc p : ℝ))) ≤
          C * Real.log L.sc.x * (L.sc.a * ((((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPL ha0.le) hu
      have t0 : 0 ≤ C * Real.log L.sc.x * (L.sc.a * (p : ℝ) ^ (-(L1 D L.sc p : ℝ))) :=
        mul_nonneg hu (mul_nonneg ha0.le hPL0)
      rw [e, if_pos m1, if_pos m2, if_pos m2]
      constructor
      · have : C * Real.log L.sc.x * (La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) + L.sc.a * (p : ℝ) ^ (-(L1 D L.sc p : ℝ))) =
          C * Real.log L.sc.x * (La K L.sc * L.sc.a / ((p : ℝ) * D.R.k)) +
          C * Real.log L.sc.x * (L.sc.a * (p : ℝ) ^ (-(L1 D L.sc p : ℝ))) := by ring
        linarith
      · have t1' := mul_le_mul_of_nonneg_left t1 hl.le
        have t3 := mul_nonneg hl.le hc3
        have t4 := mul_nonneg hlp hc4b
        rw [hc4]
        unfold c2
        linarith [hcp, hLaT, t1', t3, t4]
    · have m2 : p ∉ prB L.sc.X' := fun h => h2 (mem_prB.1 h).2
      have e : lo K L C bo p = C * (cG L + L.etaSz) * Real.logb p (2 * L.sc.a) +
          C * (rG L.sc : ℝ) * L.sc.b' * Real.log L.sc.x + 0 := by
        unfold lo
        simp only [if_pos hc0, if_pos h1, if_neg (fun h : IsResidueClassZero D p ∧ (p : ℝ) < L.sc.X' => h2 h.2)]
      rw [e, if_pos m1, if_neg m2, if_neg m2]
      constructor
      · linarith
      · have t2 : 0 ≤ Real.log p * (C * Real.log L.sc.x * (L.sc.a * ((((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4)⁻¹))) :=
          mul_nonneg hl.le (mul_nonneg hu (mul_nonneg ha0.le (inv_nonneg.2 hY.le)))
        unfold c2
        linarith [hcp, t2]
  · have m1 : p ∉ prB (L.sc.p0 D.R.k) := fun h => h1 (mem_prB.1 h).2
    by_cases h2 : (p : ℝ) < L.sc.X'
    · have m2 : p ∈ prB L.sc.X' := mem_prB.2 ⟨hp, h2⟩
      have e : lo K L C bo p = C * (cG L + L.etaSz) * Real.logb p (2 * L.sc.a) + c3 L C bo +
          C * Real.log L.sc.x * (La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) + L.sc.a / (p : ℝ) ^ 2) := by
        unfold lo c3
        simp only [if_pos hc0, if_neg h1, if_pos h2, if_pos (And.intro hc0 h2)]
      have hpp : L.sc.a / (p : ℝ) ^ 2 ≤ 1 / p * (L.sc.a / L.sc.p0 D.R.k) := by
        rw [div_mul_div_comm, one_mul]
        apply div_le_div_of_nonneg_left ha0.le (by positivity)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (not_lt.1 h1) hp0.le
      have t0 : 0 ≤ C * Real.log L.sc.x * (L.sc.a / (p : ℝ) ^ 2) := mul_nonneg hu (by positivity)
      have t1 : Real.log p * (C * Real.log L.sc.x * (L.sc.a / (p : ℝ) ^ 2)) ≤
          Real.log p / p * (C * Real.log L.sc.x * (L.sc.a / L.sc.p0 D.R.k)) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpp hu) hl.le
        calc _ ≤ Real.log p * (C * Real.log L.sc.x * (1 / p * (L.sc.a / L.sc.p0 D.R.k))) := this
          _ = _ := by ring
      rw [e, if_neg m1, if_pos m2, if_pos m2]
      constructor
      · have : C * Real.log L.sc.x * (La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) + L.sc.a / (p : ℝ) ^ 2) =
          C * Real.log L.sc.x * (La K L.sc * L.sc.a / ((p : ℝ) * D.R.k)) +
          C * Real.log L.sc.x * (L.sc.a / (p : ℝ) ^ 2) := by ring
        linarith
      · rw [hc4]
        linarith [hcp, hLaT, t1]
    · have m2 : p ∉ prB L.sc.X' := fun h => h2 (mem_prB.1 h).2
      have e : lo K L C bo p = C * (cG L + L.etaSz) * Real.logb p (2 * L.sc.a) + 0 + 0 := by
        unfold lo
        simp only [if_pos hc0, if_neg h1, if_neg h2, if_neg (fun h : IsResidueClassZero D p ∧ (p : ℝ) < L.sc.X' => h2 h.2)]
      rw [e, if_neg m1, if_neg m2, if_neg m2]
      constructor
      · linarith
      · linarith [hcp]
end Formalism.MainNotions.AuxBlock8.Pf.G5
