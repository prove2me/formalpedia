-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.frameF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:32:31.88987+00:00
-- url     : https://prove2.me/submissions/b9bab0fc-1e32-47a2-bd32-0694ee39c596

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_91.hex_66.Thm_Formalism_MainNotions_Lnk_frame_at_of
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_86.hex_64.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_hsg
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters.MatrixLatticeEstimates NumberField Matrix Module
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (CH C0 : ℝ) (hCH : 0 < CH) (hC0 : 1 ≤ C0)
    (hReal : FrameRealF Fm CH) (hLat : LatF Fm) (cPr : ChosenProviso Fm C0) (cCo : ChosenCode Fm C0 CH)
    (hNF : NuFullF Fm) : FrameF Fm CH := by
  obtain ⟨a0, hReal⟩ := hReal
  obtain ⟨a1, hLat⟩ := hLat
  obtain ⟨a2, cPr⟩ := cPr
  obtain ⟨a3, cCo⟩ := cCo
  obtain ⟨a4, hNF⟩ := hNF
  refine ⟨Fm.x1 + 1 + |a0| + |a1| + |a2| + |a3| + |a4| + (20 : ℝ) ^ (1 / CH), fun x hx => ?_⟩
  have hpos := Fm.one_lt_family_threshold
  have h20 : (0 : ℝ) < (20 : ℝ) ^ (1 / CH) := Real.rpow_pos_of_pos (by norm_num) _
  have b0 := abs_nonneg a0
  have b1 := abs_nonneg a1
  have b2 := abs_nonneg a2
  have b3 := abs_nonneg a3
  have b4 := abs_nonneg a4
  have hx1 : Fm.x1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have e0 : x ≥ a0 := by linarith [le_abs_self a0]
  have e1 : x ≥ a1 := by linarith [le_abs_self a1]
  have e2 : x ≥ a2 := by linarith [le_abs_self a2]
  have e3 : x ≥ a3 := by linarith [le_abs_self a3]
  have e4 : x ≥ a4 := by linarith [le_abs_self a4]
  have e5 : (20 : ℝ) ^ (1 / CH) ≤ x := by linarith
  have hxC : (20 : ℝ) ≤ x ^ CH := by
    calc (20 : ℝ) = ((20 : ℝ) ^ (1 / CH)) ^ CH := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hCH.ne', Real.rpow_one]
      _ ≤ x ^ CH := Real.rpow_le_rpow h20.le e5 hCH.le
  have hxCpos : 0 < x ^ CH := by linarith
  have hsg : x ^ (-CH) = (x ^ CH)⁻¹ := Real.rpow_neg hx0.le CH
  have hsg20 : x ^ (-CH) ≤ 1 / 20 := by
    rw [hsg, one_div]; exact inv_anti₀ (by norm_num) hxC
  obtain ⟨de, eB, d0, d4, f0, f4, hnum, hR⟩ := hReal x e0
  refine ⟨5 * x ^ (-CH) + 3 * Real.sqrt de, eB, by positivity, f0, f4, ?_, fun i => ?_⟩
  · have h5 : 5 * x ^ (-CH) * x ^ CH = 5 := by rw [hsg, mul_assoc, inv_mul_cancel₀ hxCpos.ne', mul_one]
    calc (5 * x ^ (-CH) + 3 * Real.sqrt de + 4 * Real.sqrt eB) * x ^ CH
        = 5 * x ^ (-CH) * x ^ CH + (3 * Real.sqrt de + 4 * Real.sqrt eB) * x ^ CH := by ring
      _ ≤ 5 + 1 := by rw [h5]; linarith
      _ = 6 := by norm_num
  · exact frame_at_of (Fm.L x i) C0 CH (x ^ (-CH)) de eB (by rw [Fm.L_x x i hx1]) hsg20 d0 d4 hC0 (hR i)
      (cPr x e2 i) (cCo x e3 i) (hNF x e4 i) (hLat x e1 i)
end Formalism.MainNotions.Lnk
