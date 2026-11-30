-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.volume_constant_main_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:26:17.473681+00:00
-- url     : https://prove2.me/submissions/fc1b2977-be43-47da-96f7-35fe930809f9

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
import Theorems.hex_70.hex_e7.Thm_Formalism_MainNotions_BridgeLemma_superfactorial_pos
import Theorems.hex_2d.hex_14.Thm_Formalism_MainNotions_BridgeLemma_unitary_group_volume_formula
import Theorems.hex_d8.hex_da.Thm_Formalism_MainNotions_BridgeLemma_triangular_number_succ_alt
import Theorems.hex_0d.hex_a4.Thm_Formalism_MainNotions_BridgeLemma_superfactorial_succ
import Theorems.hex_15.hex_c3.Thm_Formalism_MainNotions_BridgeLemma_triangular_number_top
import Theorems.hex_b2.hex_c1.Thm_Formalism_MainNotions_BridgeLemma_exp_pow_factorial_le_exp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.FourierDecayAlt Finset
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k r m n : ℕ) (hm : m = 2 * r + 2) (hn : n = k + 2 * r + 1) (hk : 1 ≤ k)
    (v g T T' dp Vu ds B1 B2 : ℝ) (hv : 0 < v) (hg : 0 < g) (hT : 0 < T) (hT' : 0 < T') (hdp : 0 ≤ dp)
    (hVu : 0 < Vu) (hds : 0 < ds)
    (hfin : Real.exp 1 * (2 * v * g) ^ ((r + 1) * (2 * r + 1)) * B1 ≤
      T * T' * (2 * v) ^ (((m : ℝ) - 1) / 2) * B2) (hB1 : 0 ≤ B1) :
    (Real.exp 1 * Real.pi * (g ^ m)⁻¹ / (T * k * v)) ^ k *
      ((T * T') ^ (k - 1) * (dp * (Vu / superfactorial k) * UnitaryVolumeMass.volU n * UnitaryVolumeMass.volU (k - 1) /
        (ds * UnitaryVolumeMass.volU k ^ 2 * (2 * v) ^ (2 * r * k))) * B1) ≤
    dp * (Sz.TcritPow k m (Real.pi / v) (2 * v) g (ds * superfactorial n) Vu / T' ^ k)⁻¹ * B2 := by
  subst hm hn
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * r + 2 - 1 = 2 * r + 1 := by omega
  have e2 : (2 * r + 2) * (2 * r + 1) / 2 = (r + 1) * (2 * r + 1) := by
    rw [show (2 * r + 2) * (2 * r + 1) = 2 * ((r + 1) * (2 * r + 1)) by ring]; simp
  unfold Sz.TcritPow
  rw [e1, e2, Real.rpow_neg (by positivity)]
  simp only [Nat.add_sub_cancel]
  set rp : ℝ := (2 * v) ^ ((((2 * r + 2 : ℕ) : ℝ) - 1) / 2) with hrp
  have hrp0 : 0 < rp := by positivity
  rw [unitary_group_volume_formula (j + 1 + 2 * r + 1), unitary_group_volume_formula (j + 1), unitary_group_volume_formula j, triangular_number_top, triangular_number_succ_alt, superfactorial_succ j]
  set q : ℕ := (r + 1) * (2 * r + 1) with hq
  set Fn : ℝ := superfactorial (j + 1 + 2 * r + 1) with hFn
  set Fj : ℝ := superfactorial j with hFj
  have hFn0 : 0 < Fn := superfactorial_pos _
  have hFj0 : 0 < Fj := superfactorial_pos _
  have hjf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  set Z : ℝ := dp * Vu * (2 * Real.pi) ^ ((2 * r + 1) * (j + 1) + q) * T' ^ (j + 1) /
    ((2 * v) ^ ((2 * r + 1) * (j + 1) + q) * g ^ ((j + 1) * (2 * r + 2) + q) * ds * Fn) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hL : (Real.exp 1 * Real.pi * (g ^ (2 * r + 2))⁻¹ / (T * ((j + 1 : ℕ) : ℝ) * v)) ^ (j + 1) *
      ((T * T') ^ j * (dp * (Vu / (Fj * (j.factorial : ℝ))) *
          ((2 * Real.pi) ^ (triangularNumber j + (j + 1) + ((2 * r + 1) * (j + 1) + q)) / Fn) *
          ((2 * Real.pi) ^ triangularNumber j / Fj) /
        (ds * ((2 * Real.pi) ^ (triangularNumber j + (j + 1)) / (Fj * (j.factorial : ℝ))) ^ 2 *
          (2 * v) ^ (2 * r * (j + 1)))) * B1) =
      Z / (T * T') * ((Real.exp 1 / ((j : ℝ) + 1)) ^ (j + 1) * (j.factorial : ℝ) * (2 * v * g) ^ q * B1) := by
    rw [hZ]
    push_cast
    simp only [div_pow, mul_pow, inv_pow]
    field_simp
    ring
  have hR : dp * (((Real.pi / v) ^ ((2 * r + 1) * (j + 1) + q))⁻¹ * rp⁻¹ * g ^ ((j + 1) * (2 * r + 2) + q) *
      (ds * Fn) / Vu / T' ^ (j + 1))⁻¹ * B2 = Z / (T * T') * (T * T' * rp * B2) := by
    rw [hZ]
    simp only [div_pow, mul_pow]
    field_simp
  rw [hL, hR]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs := exp_pow_factorial_le_exp j
  calc (Real.exp 1 / ((j : ℝ) + 1)) ^ (j + 1) * (j.factorial : ℝ) * (2 * v * g) ^ q * B1
      ≤ Real.exp 1 * (2 * v * g) ^ q * B1 := by gcongr
    _ ≤ T * T' * rp * B2 := hfin
end Formalism.MainNotions.BridgeLemma
