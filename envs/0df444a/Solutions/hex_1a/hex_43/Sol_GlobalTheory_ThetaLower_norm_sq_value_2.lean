-- Prove2me | solution 2 for GlobalTheory.ThetaLower.norm_sq_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:20:15.525275+00:00
-- url     : https://prove2.me/submissions/8785dc6d-398d-4c73-9f3c-c0024960072c

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsBlockProd
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValCAlpha
import Definitions.hex_76.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_AnChart
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_56.hex_92.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupGenTies
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_GCauchyHolds
import Definitions.hex_f0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_SemicharUnitFrame
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactor
import Definitions.hex_f6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaFunctionTorusL2Norm
import Definitions.hex_76.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_RelabellingGoodEmbeddingIsTypeFn
import Definitions.hex_3c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleValuePeriods
import Definitions.hex_a2.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivLevelSqEqAlpha
import Definitions.hex_da.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HmEqDiagonal
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfRows
import Definitions.hex_f5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsTorusAtOfIsTorusOf
import Definitions.hex_ea.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivProdFockEqTranslate
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsPiActLOfIsTorusOf
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsRepsLevelTranslates
import Definitions.hex_a3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DatumNsmulEqZero
import Definitions.hex_75.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DeterminantBlockProductRenameTorusPolynomial
import Definitions.hex_97.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumLeFinsumOfSurjectsOntoFinset
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaLower
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal GlobalTheory.BlockTh GlobalTheory.EtaAn
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ThetaLower
theorem _root_.solution (v κ D : ℂ) (M d : ℕ) (t : ℝ) (hM : (0 : ℝ) < M) (ht : 0 ≤ t) (hκ : ‖κ‖ ^ 2 = (M : ℝ) ^ d)
    (hv : v = ((M : ℂ)⁻¹) ^ d * (κ * (((Real.sqrt t : ℝ) : ℂ) ^ d * D))) : ‖v‖ ^ 2 = (t / M) ^ d * ‖D‖ ^ 2 := by
  rw [hv, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, hκ, norm_pow, norm_pow, norm_inv,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← pow_mul, ← pow_mul,
    mul_comm d 2, pow_mul, pow_mul, Real.sq_sqrt ht, ← _root_.mul_assoc, ← _root_.mul_assoc, ← mul_pow, ← mul_pow]
  congr 2
  field_simp
end GlobalTheory.ThetaLower
