-- Prove2me | solution 1 for GlobalTheory.SigmaConj.theta_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:54:03.924639+00:00
-- url     : https://prove2.me/submissions/fd9ee00f-eb98-43af-8b45-15e58de46aca

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_11.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsMulEqPolynomialWeierstrassP
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_81.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
import Theorems.hex_2e.hex_66.Thm_GlobalTheory_SigmaConj_ode_unique
import Theorems.hex_1a.hex_ae.Thm_GlobalTheory_SigmaConj_ode_reduce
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Topology
open Filter
noncomputable section
open GlobalTheory GlobalTheory.SigmaConj
open PowerSeries
variable {R S : Type} [CommRing R] [CommRing S]
namespace GlobalTheory.SigmaConj
theorem _root_.solution {s a b : ℂ} {A B : ℂ⟦X⟧} (hA0 : coeff 0 A = 0) (hA1 : coeff 1 A = 1)
    (hA2 : coeff 2 A = 0) (hB0 : coeff 0 B = 0) (hB1 : coeff 1 B = 1) (hB2 : coeff 2 B = 0)
    (hA : OdeSer s a b A) (hB : OdeSer s a b B) : A = B := by
  obtain ⟨U, rfl⟩ : X ∣ A := X_dvd_iff.2 (by simpa using hA0)
  obtain ⟨T, rfl⟩ : X ∣ B := X_dvd_iff.2 (by simpa using hB0)
  rw [coeff_succ_X_mul] at hA1 hA2 hB1 hB2
  simp only [coeff_zero_eq_constantCoeff] at hA1 hB1
  have hUV : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hA1])
  have hTV : T * T⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hB1])
  have hV0 : constantCoeff U⁻¹ = 1 := by simp [hA1]
  have hV1 : constantCoeff T⁻¹ = 1 := by simp [hB1]
  generalize U⁻¹ = V at hUV hV0
  generalize T⁻¹ = Y at hTV hV1
  have hPQ := ode_unique (by simp [wSer, Derivation.leibniz, hA1, hV0])
    (by simp [wSer, Derivation.leibniz, hB1, hV1]) (ode_reduce hUV hA) (ode_reduce hTV hB)
  have dV : d⁄dX ℂ V = -V ^ 2 * d⁄dX ℂ U := by
    have := congrArg (d⁄dX ℂ) hUV
    simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at this
    linear_combination V * this - d⁄dX ℂ V * hUV
  have dY : d⁄dX ℂ Y = -Y ^ 2 * d⁄dX ℂ T := by
    have := congrArg (d⁄dX ℂ) hTV
    simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at this
    linear_combination Y * this - d⁄dX ℂ Y * hTV
  have h1 : d⁄dX ℂ U * V = d⁄dX ℂ T * Y := by
    refine derivative.ext ?_ ?_
    · apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℂ)))
      simp only [wSer, Derivation.leibniz, smul_eq_mul, derivative_X, map_add, mul_one] at hPQ ⊢
      rw [dV, dY]
      linear_combination -hPQ + ((U * V + 1) * (1 - C s * X ^ 2) - X ^ 2 * V * d⁄dX ℂ (d⁄dX ℂ U)) * hUV
        - ((T * Y + 1) * (1 - C s * X ^ 2) - X ^ 2 * Y * d⁄dX ℂ (d⁄dX ℂ T)) * hTV
    · have e : ∀ F : ℂ⟦X⟧, constantCoeff (d⁄dX ℂ F) = coeff 1 F := fun F => by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]; simp
      rw [map_mul, map_mul, e, e, hA2, hB2, zero_mul, zero_mul]
  have h2 : U * Y = 1 := by
    refine derivative.ext ?_ (by simp [hA1, hV1])
    simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero]
    rw [dY]
    linear_combination U * Y * h1 - Y * d⁄dX ℂ U * hUV
  have : U = T := by linear_combination T * h2 - U * hTV
  rw [this]
end GlobalTheory.SigmaConj
