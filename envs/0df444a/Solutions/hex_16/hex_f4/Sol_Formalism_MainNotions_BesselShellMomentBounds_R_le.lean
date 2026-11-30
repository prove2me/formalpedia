-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.R_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:40:55.657138+00:00
-- url     : https://prove2.me/submissions/44f56416-3ac5-460e-b619-16b5f829a6eb

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (b C1 Ch ka n t : ℝ) (hb : 2 ≤ b) (hC1 : 1 ≤ C1) (hn1 : 1 ≤ n) (hn : n ≤ b) (hka : 0 < ka)
    (hkinv : ka⁻¹ ≤ b ^ Ch) (ht0 : 0 ≤ t) (ht : t ≤ b) :
    C1 * n ^ 2 * (b + t) / ka ≤ b ^ (Real.logb 2 C1 + 4 + |Ch|) := by
  have hb0 : (0:ℝ) < b := by linarith
  have hb1 : (1:ℝ) ≤ b := by linarith
  have hL : 0 ≤ Real.logb 2 C1 := Real.logb_nonneg one_lt_two hC1
  have hC1b : C1 ≤ b ^ Real.logb 2 C1 := by
    calc C1 = (2:ℝ) ^ Real.logb 2 C1 := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ b ^ Real.logb 2 C1 := Real.rpow_le_rpow (by norm_num) hb hL
  have hn2 : n ^ 2 ≤ b ^ (2:ℝ) := by
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (by linarith) hn 2
  have hbt : b + t ≤ b ^ (2:ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have hka' : 1 / ka ≤ b ^ |Ch| := by
    rw [one_div]
    exact hkinv.trans (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self Ch))
  have p1 : 0 ≤ b ^ Real.logb 2 C1 := Real.rpow_nonneg hb0.le _
  have p2 : 0 ≤ b ^ (2:ℝ) := Real.rpow_nonneg hb0.le _
  have h1 : C1 * n ^ 2 ≤ b ^ Real.logb 2 C1 * b ^ (2:ℝ) := mul_le_mul hC1b hn2 (sq_nonneg n) p1
  have h2 : C1 * n ^ 2 * (b + t) ≤ b ^ Real.logb 2 C1 * b ^ (2:ℝ) * b ^ (2:ℝ) :=
    mul_le_mul h1 hbt (by linarith) (mul_nonneg p1 p2)
  have h3 : C1 * n ^ 2 * (b + t) * (1 / ka) ≤ b ^ Real.logb 2 C1 * b ^ (2:ℝ) * b ^ (2:ℝ) * b ^ |Ch| :=
    mul_le_mul h2 hka' (le_of_lt (one_div_pos.mpr hka)) (mul_nonneg (mul_nonneg p1 p2) p2)
  calc C1 * n ^ 2 * (b + t) / ka = C1 * n ^ 2 * (b + t) * (1 / ka) := by ring
    _ ≤ b ^ Real.logb 2 C1 * b ^ (2:ℝ) * b ^ (2:ℝ) * b ^ |Ch| := h3
    _ = b ^ (Real.logb 2 C1 + 4 + |Ch|) := by
        rw [← Real.rpow_add hb0, ← Real.rpow_add hb0, ← Real.rpow_add hb0]
        congr 1
        ring
end Formalism.MainNotions.BesselShellMomentBounds
