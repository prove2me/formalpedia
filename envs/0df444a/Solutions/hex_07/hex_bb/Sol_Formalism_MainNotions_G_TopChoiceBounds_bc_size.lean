-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bc_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:20:51.695613+00:00
-- url     : https://prove2.me/submissions/1afbd58e-601c-4641-a62c-ef9779ffc549

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_7a.hex_8f.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_size_real
import Theorems.hex_37.hex_a2.Thm_Formalism_MainNotions_G_TopChoiceBounds_one_le_log_of_three_le_bis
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (r : ℕ) (de h x : ℝ) (hh : 0 ≤ h) (hde : 0 < de) (hde1 : de ≤ 1) (hx : 3 ≤ x) :
    (goodG' r de h x : ℝ) * de ≤ logBoundConstant r h * Real.log x ∧
      (orbitWindowCount r de h x : ℝ) ≤ 16.8 * ((goodG' r de h x : ℝ) * de) ∧ (0 : ℝ) < goodG' r de h x := by
  have hlx := one_le_log_of_three_le_bis hx
  have hP0 : 0 < (10 : ℝ) ^ (-((6 * r + 1 : ℕ) : ℤ)) := by positivity
  have hP1 : (10 : ℝ) ^ (-((6 * r + 1 : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by norm_num) (by positivity))
  have hu1 : 1 / de ≤ (goodU de : ℝ) := Nat.le_ceil _
  have hu2 : (goodU de : ℝ) < 1 / de + 1 := Nat.ceil_lt_add_one (by positivity)
  have hud1 : 1 ≤ (goodU de : ℝ) * de := by rwa [div_le_iff₀ hde] at hu1
  have hud2 : (goodU de : ℝ) * de ≤ 2 := by
    have h' : (goodU de : ℝ) * de < (1 / de + 1) * de := mul_lt_mul_of_pos_right hu2 hde
    have e : (1 / de + 1) * de = 1 + de := by field_simp
    linarith
  have hM1 : (h + 3) * Real.log x / (10 : ℝ) ^ (-((6 * r + 1 : ℕ) : ℤ)) ≤ (orbitSmallMultiplicity r h x : ℝ) := Nat.le_ceil _
  have hM2 : (orbitSmallMultiplicity r h x : ℝ) < (h + 3) * Real.log x / (10 : ℝ) ^ (-((6 * r + 1 : ℕ) : ℤ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hG : (goodG' r de h x : ℝ) = ((orbitSmallMultiplicity r h x : ℝ) + 5) * ((6 * (r : ℝ) + 1) * (goodU de : ℝ)) := by
    unfold goodG' goodEll
    push_cast
    ring
  have hB : (h + 3) * Real.logb 2 x ≤ 2 * ((h + 3) * Real.log x) := by
    have hl2 := Real.log_two_gt_d9
    have : Real.logb 2 x ≤ 2 * Real.log x := by
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  have hN1 : (orbitWindowCount r de h x : ℝ) ≤
      max (6 * Real.exp 1 * (goodG' r de h x : ℝ) * de) ((h + 3) * Real.logb 2 x) + 2 := by
    unfold orbitWindowCount
    push_cast
    have := Nat.ceil_lt_add_one (a := max (6 * Real.exp 1 * (goodG' r de h x : ℝ) * de) ((h + 3) * Real.logb 2 x))
      (le_max_of_le_left (by positivity))
    linarith
  have hR : (1 : ℝ) ≤ 6 * (r : ℝ) + 1 := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  unfold logBoundConstant
  exact bc_size_real (goodG' r de h x) (orbitWindowCount r de h x) (goodU de) (orbitSmallMultiplicity r h x) _ de h (Real.log x)
    (6 * (r : ℝ) + 1) _ hR hh hde hlx hP0 hP1 hud1 hud2 hM1 hM2.le hG hB hN1
end Formalism.MainNotions.G.TopChoiceBounds
