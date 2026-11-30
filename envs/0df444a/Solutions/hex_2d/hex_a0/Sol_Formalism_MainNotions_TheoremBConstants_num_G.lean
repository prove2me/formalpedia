-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.num_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:33:45.052041+00:00
-- url     : https://prove2.me/submissions/d0dc99f9-ad75-469d-b645-68e172146614

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Theorems.hex_84.hex_82.Thm_Formalism_MainNotions_TheoremBConstants_max_inv_mul_le
import Theorems.hex_ab.hex_b0.Thm_Formalism_MainNotions_TheoremBConstants_alfProd_inv_le_b
import Theorems.hex_dd.hex_b2.Thm_Formalism_MainNotions_TheoremBConstants_GsC_pos
import Theorems.hex_c5.hex_83.Thm_Formalism_MainNotions_TheoremBConstants_num_Gs
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution (D : D7) (Ch Cb2 b : ℝ) (hCh : 0 ≤ Ch) (hCb2 : 0 ≤ Cb2) (hb : 2 ≤ b) (hka : 0 < kaRe D)
    (hk1 : kaRe D ≤ b ^ Ch) (hk2 : (kaRe D)⁻¹ ≤ b ^ Ch) (A : ℕ)
    (hA : Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 ≤ A) (x : ℝ) (hx : x ≠ 0) :
    max 1 (1 / (GsC D (kaRe D) * (((∏ i : Fin D.R.rS, alf D i) ^ 2) ^ 2 * x))) ^
        (Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) ≤
      b ^ ((3 + 3 * Ch) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * (Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2)) *
        max 1 (1 / |x|) ^ A := by
  have hb0 : 0 < b := by linarith
  have hb1 : (1 : ℝ) ≤ b := by linarith
  set m : ℝ := ((2 * D.R.rS + 2 : ℕ) : ℝ) with hm
  set P4 : ℝ := ((∏ i : Fin D.R.rS, alf D i) ^ 2) ^ 2 with hP4
  set E : ℝ := Cb2 * m ^ 2 with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hGs := GsC_pos D (kaRe D) hka
  have hM2 : (1 : ℝ) ≤ max 1 (1 / |x|) := le_max_left _ _
  have hX0 : 0 ≤ (3 + 3 * Ch) * m ^ 2 := by positivity
  have hB1 : (1 : ℝ) ≤ b ^ ((3 + 3 * Ch) * m ^ 2 * E) := Real.one_le_rpow hb1 (mul_nonneg hX0 hE0)
  have hM2A : max 1 (1 / |x|) ^ E ≤ max 1 (1 / |x|) ^ A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM2 hA
  rcases (show 0 ≤ P4 by rw [hP4]; positivity).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [zero_mul, mul_zero, div_zero, max_eq_left zero_le_one, Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hM2)
  · have hc : 0 < GsC D (kaRe D) * P4 := mul_pos hGs hpos
    have key := max_inv_mul_le hc hx
    rw [mul_assoc] at key
    have hinv : 1 / (GsC D (kaRe D) * P4) ≤ b ^ ((3 + 3 * Ch) * m ^ 2) := by
      have g1 := num_Gs D Ch b (kaRe D) hCh hb hka hk1 hk2
      have g2 := alfProd_inv_le_b D Ch b hCh hb hka hk2 D.R.rS (by omega)
      rw [one_div, mul_inv]
      calc (GsC D (kaRe D))⁻¹ * P4⁻¹ ≤ b ^ (2 * Ch * m ^ 2) * b ^ ((3 + Ch) * m ^ 2) :=
            mul_le_mul g1 g2 (inv_nonneg.mpr hpos.le) (Real.rpow_nonneg hb0.le _)
        _ = b ^ ((3 + 3 * Ch) * m ^ 2) := by
            rw [← Real.rpow_add hb0]
            congr 1
            ring
    have hM1 : max 1 (1 / (GsC D (kaRe D) * P4)) ≤ b ^ ((3 + 3 * Ch) * m ^ 2) :=
      max_le (Real.one_le_rpow hb1 hX0) hinv
    have hM10 : (0 : ℝ) ≤ max 1 (1 / (GsC D (kaRe D) * P4)) := le_trans zero_le_one (le_max_left _ _)
    calc max 1 (1 / (GsC D (kaRe D) * (P4 * x))) ^ E
        ≤ (max 1 (1 / (GsC D (kaRe D) * P4)) * max 1 (1 / |x|)) ^ E :=
          Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) key hE0
      _ = max 1 (1 / (GsC D (kaRe D) * P4)) ^ E * max 1 (1 / |x|) ^ E :=
          Real.mul_rpow hM10 (le_trans zero_le_one hM2)
      _ ≤ (b ^ ((3 + 3 * Ch) * m ^ 2)) ^ E * max 1 (1 / |x|) ^ A :=
          mul_le_mul (Real.rpow_le_rpow hM10 hM1 hE0) hM2A
            (Real.rpow_nonneg (le_trans zero_le_one hM2) _)
            (Real.rpow_nonneg (Real.rpow_nonneg hb0.le _) _)
      _ = b ^ ((3 + 3 * Ch) * m ^ 2 * E) * max 1 (1 / |x|) ^ A := by
          rw [← Real.rpow_mul hb0.le]
end Formalism.MainNotions.TheoremBConstants
