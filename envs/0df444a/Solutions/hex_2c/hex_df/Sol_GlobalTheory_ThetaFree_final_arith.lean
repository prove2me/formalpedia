-- Prove2me | solution 1 for GlobalTheory.ThetaFree.final_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:15:31.958362+00:00
-- url     : https://prove2.me/submissions/a4b11b9a-ee22-4533-9e5a-ce6403d82fc6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_e4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevUniformBoundPeriodicStatement
import Definitions.hex_a4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicityLevelHeightBound
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativePreservesSchwartz
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_ec.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormArchLeSupInfinite
import Definitions.hex_5c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundUnitaryAction
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundCoordinates
import Definitions.hex_97.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearCoordinates
import Definitions.hex_5a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearMatrix
import Definitions.hex_8d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterTrivialImpliesIntegralTrace
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominator
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModerateGrowth
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay GlobalTheory.ThetaDenom
open scoped TensorProduct NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThetaFree
namespace GlobalTheory.ThetaFree
theorem _root_.solution (P A S H m c₅ C₃ C₄ C₂ B₀ : ℝ) (N a k₄ ℓ : ℕ) (hP0 : 0 ≤ P) (hA0 : 0 ≤ A)
    (hA : A ≤ max c₅ 1 * (1 + S)) (hm0 : 0 ≤ m) (hm : m ≤ C₄ * H ^ k₄) (hH : 1 ≤ H)
    (key : P * (1 + S) ^ N ≤ C₃ * m ^ a * (1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0)) :
    P * A ^ N ≤ max c₅ 1 ^ N * (max C₃ 0 * (max C₄ 1 ^ a * (1 + max C₂ 1 ^ (2 * ℓ) * max B₀ 0))) *
      H ^ (k₄ * a + 2 * ℓ) := by
  have hB₀' : (0 : ℝ) ≤ max B₀ 0 := le_max_right _ _
  have hC₂' : (1 : ℝ) ≤ max C₂ 1 := le_max_right _ _
  have hc₅' : (1 : ℝ) ≤ max c₅ 1 := le_max_right _ _
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hm' : m ≤ max C₄ 1 * H ^ k₄ :=
    hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hH0 _))
  have hBw0 : 0 ≤ (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0 := mul_nonneg (pow_nonneg (by positivity) _) hB₀'
  have h1B : 1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0 ≤ (1 + max C₂ 1 ^ (2 * ℓ) * max B₀ 0) * H ^ (2 * ℓ) := by
    have hH1 : 1 ≤ H ^ (2 * ℓ) := one_le_pow₀ hH
    rw [mul_pow]
    nlinarith [pow_nonneg (show (0:ℝ) ≤ max C₂ 1 by linarith) (2 * ℓ)]
  calc P * A ^ N ≤ P * (max c₅ 1 * (1 + S)) ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hA N) hP0
    _ = max c₅ 1 ^ N * (P * (1 + S) ^ N) := by rw [mul_pow]; ring
    _ ≤ max c₅ 1 ^ N * (C₃ * m ^ a * (1 + (max C₂ 1 * H) ^ (2 * ℓ) * max B₀ 0)) :=
        mul_le_mul_of_nonneg_left key (pow_nonneg (by linarith) _)
    _ ≤ max c₅ 1 ^ N * (max C₃ 0 * (max C₄ 1 * H ^ k₄) ^ a * ((1 + max C₂ 1 ^ (2 * ℓ) * max B₀ 0) * H ^ (2 * ℓ))) := by
        gcongr
        · exact le_max_left _ _
    _ = _ := by
        rw [mul_pow, ← pow_mul, pow_add, mul_comm k₄ a]
        ring
end GlobalTheory.ThetaFree
