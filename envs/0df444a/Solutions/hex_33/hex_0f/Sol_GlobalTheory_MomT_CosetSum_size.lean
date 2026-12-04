-- Prove2me | solution 1 for GlobalTheory.MomT.CosetSum.size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:28.450572+00:00
-- url     : https://prove2.me/submissions/ca4bc52e-0be4-4fba-af1a-5149f5fea3da

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Theorems.hex_9a.hex_37.Thm_GlobalTheory_MomT_CosetSum_lamC_mul
import Theorems.hex_04.hex_95.Thm_GlobalTheory_MomT_CosetSum_lamC_nat
import Theorems.hex_e5.hex_5a.Thm_GlobalTheory_MomT_CosetSum_norm_le_of_dvd
import Theorems.hex_5e.hex_c5.Thm_GlobalTheory_MomT_CosetSum_norm_p
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_MomT_CosetSum_norm_unit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.MomT.CosetSum
theorem _root_.solution (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (κ ζ : ℂ) (F n j k u : ℕ) (hκ : κ ∈ TaylorLogMetric.Qbar) (hκ' : ‖TaylorLogMetric.lamC lam κ‖ ^ 2 ≤ (p : ℝ) ^ F)
    (hζ : ζ ∈ TaylorLogMetric.Qbar) (hζ' : ‖TaylorLogMetric.lamC lam ζ‖ = 1) (hn : n ≠ 0) (hk : k ∣ p ^ F) (hu : ¬ p ∣ u) (hd : n ∣ u * (j * k)) :
    (n : ℂ)⁻¹ * j * (((Real.sqrt (k : ℝ) : ℝ) : ℂ) * κ) * ζ ∈ TaylorLogMetric.Qbar ∧
    ‖TaylorLogMetric.lamC lam ((n : ℂ)⁻¹ * j * (((Real.sqrt (k : ℝ) : ℝ) : ℂ) * κ) * ζ)‖ ≤ ‖((p : ℂ_[p]) ^ F)⁻¹‖ := by
  have hs2 : ((Real.sqrt (k : ℝ) : ℝ) : ℂ) * ((Real.sqrt (k : ℝ) : ℝ) : ℂ) = k := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k)]; simp
  have hs : ((Real.sqrt (k : ℝ) : ℝ) : ℂ) ∈ TaylorLogMetric.Qbar := by
    rw [mem_algebraicClosure_iff]
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [sq, hs2]; exact isAlgebraic_natCast k
  have hnQ := natCast_mem TaylorLogMetric.Qbar n
  have hjQ := natCast_mem TaylorLogMetric.Qbar j
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨mul_mem (mul_mem (mul_mem (inv_mem hnQ) hjQ) (mul_mem hs hκ)) hζ, ?_⟩
  rw [lamC_mul lam (mul_mem (mul_mem (inv_mem hnQ) hjQ) (mul_mem hs hκ)) hζ,
    lamC_mul lam (mul_mem (inv_mem hnQ) hjQ) (mul_mem hs hκ), lamC_mul lam hs hκ, lamC_mul lam (inv_mem hnQ) hjQ, lamC_nat]
  have e1 : ‖TaylorLogMetric.lamC lam (n : ℂ)⁻¹‖ * ‖(n : ℂ_[p])‖ = 1 := by
    rw [← norm_mul, ← lamC_nat lam n, ← lamC_mul lam (inv_mem hnQ) hnQ, inv_mul_cancel₀ hn']
    have := lamC_nat lam 1
    rw [Nat.cast_one] at this
    rw [this]; simp
  have e2 : ‖TaylorLogMetric.lamC lam ((Real.sqrt (k : ℝ) : ℝ) : ℂ)‖ ^ 2 = ‖(k : ℂ_[p])‖ := by
    rw [sq, ← norm_mul, ← lamC_mul lam hs hs, hs2, lamC_nat]
  have e3 : ‖(j : ℂ_[p])‖ * ‖(k : ℂ_[p])‖ ≤ ‖(n : ℂ_[p])‖ := by
    have := norm_le_of_dvd (p := p) hd
    rwa [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, norm_unit hu, one_mul] at this
  have hp : (0 : ℝ) < (p : ℝ) ^ F := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) F
  have e4 : 1 ≤ (p : ℝ) ^ F * ‖(k : ℂ_[p])‖ := by
    have := norm_le_of_dvd (p := p) hk
    rw [Nat.cast_pow, norm_pow, norm_p, inv_pow] at this
    rwa [inv_le_iff_one_le_mul₀' hp] at this
  rw [norm_inv, norm_pow, norm_p, inv_pow, inv_inv, norm_mul, norm_mul, norm_mul, norm_mul, hζ', mul_one]
  set a := ‖TaylorLogMetric.lamC lam (n : ℂ)⁻¹‖
  set s := ‖TaylorLogMetric.lamC lam ((Real.sqrt (k : ℝ) : ℝ) : ℂ)‖
  set K := ‖TaylorLogMetric.lamC lam κ‖
  set J := ‖(j : ℂ_[p])‖
  set kk := ‖(k : ℂ_[p])‖
  set P := (p : ℝ) ^ F
  have ha : 0 ≤ a := norm_nonneg _
  have hJ : 0 ≤ J := norm_nonneg _
  have hkk : 0 ≤ kk := norm_nonneg _
  have e5 : a * J * kk ≤ 1 := by rw [← e1, mul_assoc]; exact mul_le_mul_of_nonneg_left e3 ha
  have e6 : a * J ≤ P := by nlinarith [mul_nonneg ha hJ]
  refine (pow_le_pow_iff_left₀ (by positivity) hp.le two_ne_zero).1 ?_
  calc (a * J * (s * K)) ^ 2 = (a * J) * ((a * J * kk) * K ^ 2) := by rw [← e2]; ring
    _ ≤ P * (1 * P) := by gcongr
    _ = P ^ 2 := by ring
end GlobalTheory.MomT.CosetSum
