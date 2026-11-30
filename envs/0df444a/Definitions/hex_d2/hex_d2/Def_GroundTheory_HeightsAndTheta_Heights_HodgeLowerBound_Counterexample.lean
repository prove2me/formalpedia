-- Prove2me | Definitions.hex_d2.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:46.843171+00:00
-- url     : https://prove2.me/theorems/d2d24aa6-e285-52ea-872c-ae967fb5c848
-- title:
--   Counterexample
-- statement:
--   Definitions and structural lemmas for Counterexample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample.lean

import Mathlib
import Definitions.hex_32.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_StatementsMuMetric
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Definitions.hex_b7.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitDegree
import Definitions.hex_24.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ConservationDegreeFormOfExistence
import Theorems.hex_0b.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_fsHeight_nonneg_64c67d049ece

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo Line
section Curve
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end Curve
section Point
def ptIdeal : Ideal (MRing (PBlk 2)) := orbitIdeal samplePoint
end Point
section Shift
end Shift
section Main
def HtInteriorNotUniversal.Statement : Prop :=
  ∀ (II : IntersectionSystem) (hII : IsIntersectionSystem II) (R : WeightReg (PBlk 2)) (Ch rd Lval : ℝ),
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c : ℝ) (hc : 0 < c), c ≤ c₀ →
      ¬ HtInteriorArch (lineDataScaled II (fsHeight_nonneg II hII) c hc)
        (lineHodgeScaled II (fsHeight_nonneg II hII) c hc) R Ch rd Lval
example : WeightReg (PBlk 2) := weightRegRef
end Main
end GroundTheory.Heights₂.Heights.LowerBoundFree


