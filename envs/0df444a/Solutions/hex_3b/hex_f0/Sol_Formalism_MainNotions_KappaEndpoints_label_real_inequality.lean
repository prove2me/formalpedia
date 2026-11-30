-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.label_real_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:25:45.704122+00:00
-- url     : https://prove2.me/submissions/c328db9b-3b46-4f3e-aaf4-7a8bcd4e54f1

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
import Theorems.hex_a7.hex_b9.Thm_Formalism_HermitianLatticeCounting_Final_S6_expIdentity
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
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (k j : ℕ) (Q Del H S G1 G2 Cs Cp r3 : ℝ) (hQ : 0 ≤ Q) (hDel : 0 < Del) (hDH : Del ≤ H * S ^ 2)
    (hH : 1 ≤ H) (hS : 1 ≤ S) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2)
    (hexp : ((j : ℝ) + 1) + Cp * k + r3 ≤ Cs * k) :
    (Q * Del ^ (-(((k : ℝ) - 1 - j) / 2)) * G1 * S ^ (-(Cs * k))) * (Del ^ ((k : ℝ) / 2) * G2 * S ^ (Cp * k)) ≤
      Q * G1 * G2 * H ^ (((j : ℝ) + 1) / 2) * S ^ (-r3) := by
  have hS0 : 0 < S := by linarith
  have hH0 : 0 < H := by linarith
  have e1 := Formalism.HermitianLatticeCounting.Final.S6.expIdentity k j Del hDel
  have e2 : Del ^ (((j : ℝ) + 1) / 2) ≤ H ^ (((j : ℝ) + 1) / 2) * S ^ ((j : ℝ) + 1) := by
    calc Del ^ (((j : ℝ) + 1) / 2) ≤ (H * S ^ 2) ^ (((j : ℝ) + 1) / 2) :=
          Real.rpow_le_rpow hDel.le hDH (by positivity)
      _ = H ^ (((j : ℝ) + 1) / 2) * (S ^ 2) ^ (((j : ℝ) + 1) / 2) := Real.mul_rpow hH0.le (by positivity)
      _ = H ^ (((j : ℝ) + 1) / 2) * S ^ ((j : ℝ) + 1) := by
          congr 1
          rw [← Real.rpow_natCast S 2, ← Real.rpow_mul hS0.le]
          congr 1; push_cast; ring
  have e3 : S ^ ((j : ℝ) + 1) * S ^ (-(Cs * k)) * S ^ (Cp * k) ≤ S ^ (-r3) := by
    rw [← Real.rpow_add hS0, ← Real.rpow_add hS0]
    exact Real.rpow_le_rpow_of_exponent_le hS (by linarith)
  have hSa : 0 ≤ S ^ (-(Cs * k)) * S ^ (Cp * k) := by positivity
  calc (Q * Del ^ (-(((k : ℝ) - 1 - j) / 2)) * G1 * S ^ (-(Cs * k))) * (Del ^ ((k : ℝ) / 2) * G2 * S ^ (Cp * k))
      = Q * G1 * G2 * (Del ^ ((k : ℝ) / 2) * Del ^ (-(((k : ℝ) - 1 - j) / 2))) * (S ^ (-(Cs * k)) * S ^ (Cp * k)) := by ring
    _ = Q * G1 * G2 * Del ^ (((j : ℝ) + 1) / 2) * (S ^ (-(Cs * k)) * S ^ (Cp * k)) := by rw [e1]
    _ ≤ Q * G1 * G2 * (H ^ (((j : ℝ) + 1) / 2) * S ^ ((j : ℝ) + 1)) * (S ^ (-(Cs * k)) * S ^ (Cp * k)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) hSa
    _ = Q * G1 * G2 * H ^ (((j : ℝ) + 1) / 2) * (S ^ ((j : ℝ) + 1) * S ^ (-(Cs * k)) * S ^ (Cp * k)) := by ring
    _ ≤ Q * G1 * G2 * H ^ (((j : ℝ) + 1) / 2) * S ^ (-r3) :=
        mul_le_mul_of_nonneg_left e3 (by positivity)
end Formalism.MainNotions.KappaEndpoints
