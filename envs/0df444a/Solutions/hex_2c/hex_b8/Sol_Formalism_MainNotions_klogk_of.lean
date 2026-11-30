-- Prove2me | solution 1 for Formalism.MainNotions.klogk_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:35:16.619838+00:00
-- url     : https://prove2.me/submissions/f5c5604a-b950-407e-a932-404b2cb3c341

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Theorems.hex_77.hex_50.Thm_Formalism_MainNotions_sc_one_lt_L
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k
import Theorems.hex_ae.hex_36.Thm_Formalism_MainNotions_one_le_log_k
import Theorems.hex_1f.hex_da.Thm_Formalism_MainNotions_two_le_mR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT : ℝ)
    (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) (hC' : 1 ≤ C') :
    Cl * ((D.R.m : ℝ) ^ 6 * large₂.sc.L) ≤ (D.R.k : ℝ) * Real.log D.R.k := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
    a23, a24, a25⟩ := hH
  have hL := sc_one_lt_L large₂
  have hL0 : 0 ≤ large₂.sc.L := by linarith
  have hm2 := two_le_mR D
  have hk5 := five_le_k D
  have hlk := one_le_log_k D
  have hf4 : (D.R.m : ℝ) ^ 4 ≤ D.R.f := by exact_mod_cast a3
  have e0 : 0 ≤ (D.R.m : ℝ) ^ 6 * large₂.sc.L := mul_nonneg (by positivity) hL0
  have e1 : (D.R.m : ℝ) ^ 7 ≤ (D.R.m : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e2 : 0 ≤ (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := mul_nonneg (by positivity) hL0
  calc Cl * ((D.R.m : ℝ) ^ 6 * large₂.sc.L) ≤ D.R.m * ((D.R.m : ℝ) ^ 6 * large₂.sc.L) := mul_le_mul_of_nonneg_right a24 e0
    _ = (D.R.m : ℝ) ^ 7 * large₂.sc.L := by ring
    _ ≤ (D.R.m : ℝ) ^ 9 * large₂.sc.L := mul_le_mul_of_nonneg_right e1 hL0
    _ = (D.R.m : ℝ) ^ 5 * (D.R.m : ℝ) ^ 4 * large₂.sc.L := by ring
    _ ≤ (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf4 (by positivity)) hL0
    _ ≤ C' * ((D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L) := le_mul_of_one_le_left e2 hC'
    _ = C' * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := by ring
    _ ≤ D.R.k := a2
    _ ≤ (D.R.k : ℝ) * Real.log D.R.k := le_mul_of_one_le_right (by linarith) hlk
end Formalism.MainNotions
