-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierT.poly_le_decayThreshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:39:56.098054+00:00
-- url     : https://prove2.me/submissions/f6da4575-a675-4fd8-85c7-54ee6db6da8e

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_82.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PolynomialLeDecayThreshold
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierT
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {Wp Wq : NumberField.InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.L2.SG.Pf.CarrierT
theorem _root_.solution (S : Formalism.FourierDecayAlt.C.HidaSetting E Wp Wq) (Cc : ℝ) :
    Cc * ((S.G.r : ℝ) + 1) ^ 4 *
      ((S.Ntop : ℝ) * (2 * (S.G.r : ℝ) + S.G.k + 1) ^ 2 + (2 * (S.G.r : ℝ) + S.G.k + 1) ^ 3) ≤ decayThreshold Cc S.G.k S.G.r := by
  have hN : (S.Ntop : ℝ) = 20 * ((S.G.r : ℝ) + 1) := by
    simp only [Formalism.FourierDecayAlt.C.HidaSetting.Ntop, Formalism.FourierDecayAlt.C.Kst]
    push_cast
    ring
  rw [hN]
  unfold decayThreshold
  have hs : (1 : ℝ) ≤ (S.G.r : ℝ) + 1 := by linarith [(Nat.cast_nonneg S.G.r : (0 : ℝ) ≤ S.G.r)]
  have hsn : (S.G.r : ℝ) + 1 ≤ 2 * (S.G.r : ℝ) + S.G.k + 1 := by
    linarith [(Nat.cast_nonneg S.G.r : (0 : ℝ) ≤ S.G.r), (Nat.cast_nonneg S.G.k : (0 : ℝ) ≤ S.G.k)]
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = (S.G.r : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = 2 * (S.G.r : ℝ) + S.G.k + 1 := ⟨_, rfl⟩
  rw [← hs_def, ← hn_def]
  rw [← hs_def] at hs hsn
  rw [← hn_def] at hsn
  have hs0 : 0 ≤ s := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hX0 : 0 ≤ s ^ 4 * (20 * s * n ^ 2 + n ^ 3) :=
    mul_nonneg (pow_nonneg hs0 4) (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0) (sq_nonneg n))
      (pow_nonneg hn0 3))
  have hX : s ^ 4 * (20 * s * n ^ 2 + n ^ 3) ≤ 21 * n ^ 7 := by
    have h4 : s ^ 4 ≤ n ^ 4 := pow_le_pow_left₀ hs0 hsn 4
    have h1 : 20 * s * n ^ 2 + n ^ 3 ≤ 21 * n ^ 3 := by nlinarith [sq_nonneg n]
    calc s ^ 4 * (20 * s * n ^ 2 + n ^ 3) ≤ n ^ 4 * (21 * n ^ 3) := by
          apply mul_le_mul h4 h1 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0) (sq_nonneg n))
            (pow_nonneg hn0 3)) (pow_nonneg hn0 4)
      _ = 21 * n ^ 7 := by ring
  have hn7 : 0 ≤ n ^ 7 := pow_nonneg hn0 7
  calc Cc * s ^ 4 * (20 * s * n ^ 2 + n ^ 3) = Cc * (s ^ 4 * (20 * s * n ^ 2 + n ^ 3)) := by ring
    _ ≤ |Cc| * (s ^ 4 * (20 * s * n ^ 2 + n ^ 3)) :=
        mul_le_mul_of_nonneg_right (le_abs_self Cc) hX0
    _ ≤ |Cc| * (21 * n ^ 7) := mul_le_mul_of_nonneg_left hX (abs_nonneg Cc)
    _ ≤ (25000 + 21 * |Cc|) * n ^ 7 := by nlinarith [abs_nonneg Cc]
end Formalism.L2.SG.Pf.CarrierT
