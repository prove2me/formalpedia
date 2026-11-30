-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePacking_hypotheses_integers_bb7cbb0aa123
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:19:18.178604+00:00
-- url     : https://prove2.me/submissions/c137d073-b0f7-4ada-9e65-9d8f2567365b

import Mathlib
import Definitions.hex_9a.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Points
import Definitions.hex_19.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Slopes
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open scoped ContDiff
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ mCoordIdeal chartLat chartLatNm secM mcPts IsArithVar)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open AddBlockData
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution :
    (0 : ℝ) ≤ 0 ∧ (∀ x y : ℤ, |((x + y : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)|) ∧
      (∀ k x : ℤ, |((k • x : ℤ) : ℝ)| = |(k : ℝ)| * |(x : ℝ)|) ∧
      ∀ x : ℤ, x ≠ 0 → Real.exp (-0) ≤ |(x : ℝ)| := by
  refine ⟨le_rfl, fun x y ↦ ?_, fun k x ↦ by simp [abs_mul], fun x hx ↦ ?_⟩
  · push_cast
    exact abs_add_le _ _
  · rw [neg_zero, Real.exp_zero]
    have : (1 : ℤ) ≤ |x| := Int.one_le_abs hx
    exact_mod_cast this
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
