-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.chk_kexp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:25:37.400621+00:00
-- url     : https://prove2.me/submissions/f76a4069-2ef4-4b0b-a5d3-5b69acc6b2be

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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (n : ℕ) : ((n : ℝ) + 5) * Real.exp ((n : ℝ) + 5) ≤ 40 ^ (n + 3) := by
  have h3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  induction n with
  | zero =>
    have e5 : Real.exp ((0 : ℕ) + 5 : ℝ) = Real.exp 1 ^ 5 := by
      rw [Real.exp_one_pow]; norm_num
    rw [e5]
    have : Real.exp 1 ^ 5 ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 5
    norm_num at this ⊢
    linarith
  | succ n ih =>
    have e : Real.exp (((n + 1 : ℕ) : ℝ) + 5) = Real.exp ((n : ℝ) + 5) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e]
    have hp : 0 < Real.exp ((n : ℝ) + 5) := Real.exp_pos _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h6 : (((n + 1 : ℕ) : ℝ) + 5) ≤ 2 * ((n : ℝ) + 5) := by push_cast; linarith
    calc (((n + 1 : ℕ) : ℝ) + 5) * (Real.exp ((n : ℝ) + 5) * Real.exp 1)
        ≤ (2 * ((n : ℝ) + 5)) * (Real.exp ((n : ℝ) + 5) * 3) :=
          mul_le_mul h6 (mul_le_mul_of_nonneg_left h3 hp.le) (by positivity) (by positivity)
      _ = 6 * (((n : ℝ) + 5) * Real.exp ((n : ℝ) + 5)) := by ring
      _ ≤ 6 * 40 ^ (n + 3) := by linarith
      _ ≤ 40 ^ (n + 1 + 3) := by
          have hpos : (0 : ℝ) < 40 ^ (n + 3) := by positivity
          have e' : (40 : ℝ) ^ (n + 1 + 3) = 40 ^ (n + 3) * 40 := by
            rw [show n + 1 + 3 = (n + 3) + 1 from by ring]; exact pow_succ _ _
          rw [e']
          linarith
end Formalism.MainNotions.KappaEndpoints
