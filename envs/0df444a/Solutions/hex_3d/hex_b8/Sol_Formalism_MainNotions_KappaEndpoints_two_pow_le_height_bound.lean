-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.two_pow_le_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:00:05.804387+00:00
-- url     : https://prove2.me/submissions/c55e717a-e1fb-42b6-9a9e-567ee73ad9d4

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
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (b CH C : ℝ) (r m f : ℕ) (hb : 2 ≤ b) (hm : 2 * r + 2 = m) (hCH : 0 ≤ CH) (hC : 2 * (CH + 1) ≤ C) :
    (2 * b ^ (CH * (m : ℝ))) ^ (4 * r * f) ≤ Hb b C m f := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have e1 : 2 * b ^ (CH * (m : ℝ)) ≤ b ^ (CH * (m : ℝ) + 1) := by
    rw [Real.rpow_add_one hb0.ne']
    have hp := Real.rpow_pos_of_pos hb0 (CH * (m : ℝ))
    nlinarith
  have e2 : (2 * b ^ (CH * (m : ℝ))) ^ (4 * r * f) ≤ (b ^ (CH * (m : ℝ) + 1)) ^ (4 * r * f) :=
    pow_le_pow_left₀ (by positivity) e1 _
  have e3 : (b ^ (CH * (m : ℝ) + 1)) ^ (4 * r * f) = b ^ ((CH * (m : ℝ) + 1) * ((4 * r * f : ℕ) : ℝ)) :=
    (Real.rpow_mul_natCast hb0.le _ _).symm
  refine e2.trans (e3.le.trans ?_)
  unfold Hb
  refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
  have hmr : (m : ℝ) = 2 * (r : ℝ) + 2 := by rw [← hm]; push_cast; ring
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  push_cast
  have h1 : CH * (m : ℝ) + 1 ≤ (CH + 1) * (m : ℝ) := by nlinarith
  have h2 : 4 * (r : ℝ) ≤ 2 * (m : ℝ) := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  calc (CH * (m : ℝ) + 1) * (4 * (r : ℝ) * f) ≤ ((CH + 1) * (m : ℝ)) * (2 * (m : ℝ) * f) := by
        apply mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hf0) (by positivity) (by positivity)
    _ = 2 * (CH + 1) * (m : ℝ) ^ 2 * f := by ring
    _ ≤ C * (m : ℝ) ^ 2 * f := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hf0
end Formalism.MainNotions.KappaEndpoints
