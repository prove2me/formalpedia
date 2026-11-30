-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.chk_SC_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:25:34.690128+00:00
-- url     : https://prove2.me/submissions/3d90fd16-10e3-4890-b7c6-5c7d8f4f661d

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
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



set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (C A b NT de X : ℝ) (m f k : ℕ) (hC : 0 ≤ C) (hCA : 3 * C ≤ A) (hb : 1 ≤ b) (hde : 1 ≤ de)
    (hNT : 1 ≤ NT) (hk : 2 ≤ k) (hf : 1 ≤ f) (hX : 0 ≤ X)
    (hbig : C * k * b ^ (C ^ 2 * (m : ℝ) ^ 2) ≤ A ^ (k - 1)) :
    X * (de * NT) ^ (C * ((k - 1 : ℕ) : ℝ) + C * Real.log f) * ((C * k) ^ (k * f) * (Hb b C m f * NT) ^ (C * k)) ≤
      A ^ ((k - 1) * k * f) * Hb b A m f ^ A * X * (de * NT) ^ (A * ((k - 1 : ℕ) : ℝ) + A * Real.log f) := by
  have hb0 : 0 ≤ b := by linarith
  have hA : 0 ≤ A := by linarith
  have hlf : 0 ≤ Real.log f := Real.log_nonneg (by exact_mod_cast hf)
  have hNT0 : 0 ≤ NT := by linarith
  have hd : 1 ≤ de * NT := by nlinarith
  have hHb : 0 ≤ Hb b C m f := Real.rpow_nonneg hb0 _
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk

  have e1 : Hb b C m f ^ (C * k) = (b ^ (C ^ 2 * (m : ℝ) ^ 2)) ^ (k * f) := by
    unfold Hb
    rw [← Real.rpow_natCast (b ^ (C ^ 2 * (m : ℝ) ^ 2)) (k * f), ← Real.rpow_mul hb0, ← Real.rpow_mul hb0]
    congr 1
    push_cast
    ring
  have e2 : (C * k) ^ (k * f) * Hb b C m f ^ (C * k) ≤ A ^ ((k - 1) * k * f) := by
    rw [e1, ← mul_pow]
    calc (C * k * b ^ (C ^ 2 * (m : ℝ) ^ 2)) ^ (k * f) ≤ (A ^ (k - 1)) ^ (k * f) :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC (by positivity)) (Real.rpow_nonneg hb0 _)) hbig _
      _ = A ^ ((k - 1) * k * f) := by rw [← pow_mul]; congr 1; ring

  have e3 : NT ^ (C * k) ≤ (de * NT) ^ (C * k) :=
    Real.rpow_le_rpow hNT0 (by nlinarith) (by positivity)
  have e4 : (de * NT) ^ (C * ((k - 1 : ℕ) : ℝ) + C * Real.log f) * (de * NT) ^ (C * k) ≤
      (de * NT) ^ (A * ((k - 1 : ℕ) : ℝ) + A * Real.log f) := by
    rw [← Real.rpow_add (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hd ?_
    rw [hk1]
    have h5 : C * Real.log f ≤ A * Real.log f := mul_le_mul_of_nonneg_right (by linarith) hlf
    have h6 : 3 * C * ((k : ℝ) - 1) ≤ A * ((k : ℝ) - 1) := mul_le_mul_of_nonneg_right hCA (by linarith)
    nlinarith
  have e5 : 1 ≤ Hb b A m f ^ A := by
    unfold Hb
    rw [← Real.rpow_mul hb0]
    exact Real.one_le_rpow hb (by positivity)
  have p0 : 0 ≤ (de * NT) ^ (C * ((k - 1 : ℕ) : ℝ) + C * Real.log f) := Real.rpow_nonneg (by linarith) _
  have p1 : 0 ≤ A ^ ((k - 1) * k * f) := pow_nonneg hA _
  rw [Real.mul_rpow hHb hNT0]
  calc X * (de * NT) ^ (C * ((k - 1 : ℕ) : ℝ) + C * Real.log f) *
        ((C * k) ^ (k * f) * (Hb b C m f ^ (C * k) * NT ^ (C * k)))
      = ((C * k) ^ (k * f) * Hb b C m f ^ (C * k)) * X *
          ((de * NT) ^ (C * ((k - 1 : ℕ) : ℝ) + C * Real.log f) * NT ^ (C * k)) := by ring
    _ ≤ A ^ ((k - 1) * k * f) * X *
          ((de * NT) ^ (C * ((k - 1 : ℕ) : ℝ) + C * Real.log f) * (de * NT) ^ (C * k)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right e2 hX) (mul_le_mul_of_nonneg_left e3 p0)
          (mul_nonneg p0 (Real.rpow_nonneg hNT0 _)) (mul_nonneg p1 hX)
    _ ≤ A ^ ((k - 1) * k * f) * X * (de * NT) ^ (A * ((k - 1 : ℕ) : ℝ) + A * Real.log f) :=
        mul_le_mul_of_nonneg_left e4 (mul_nonneg p1 hX)
    _ ≤ A ^ ((k - 1) * k * f) * Hb b A m f ^ A * X * (de * NT) ^ (A * ((k - 1 : ℕ) : ℝ) + A * Real.log f) := by
        have q : 0 ≤ A ^ ((k - 1) * k * f) * X * (de * NT) ^ (A * ((k - 1 : ℕ) : ℝ) + A * Real.log f) :=
          mul_nonneg (mul_nonneg p1 hX) (Real.rpow_nonneg (by linarith) _)
        calc A ^ ((k - 1) * k * f) * X * (de * NT) ^ (A * ((k - 1 : ℕ) : ℝ) + A * Real.log f)
            = (A ^ ((k - 1) * k * f) * X * (de * NT) ^ (A * ((k - 1 : ℕ) : ℝ) + A * Real.log f)) * 1 := by ring
          _ ≤ (A ^ ((k - 1) * k * f) * X * (de * NT) ^ (A * ((k - 1 : ℕ) : ℝ) + A * Real.log f)) * Hb b A m f ^ A :=
              mul_le_mul_of_nonneg_left e5 q
          _ = _ := by ring
end Formalism.MainNotions.KappaEndpoints
