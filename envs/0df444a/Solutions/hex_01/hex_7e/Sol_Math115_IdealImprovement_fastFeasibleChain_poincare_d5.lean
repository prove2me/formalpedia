-- Prove2me | solution 1 for Math115.IdealImprovement.fastFeasibleChain_poincare_d5
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T06:24:36.613253+00:00
-- url     : https://prove2.me/submissions/5c3d2a44-e578-46ee-aef0-dd1d1e9341d2

import Definitions.hex_a5.hex_86.Def_CMath115IdealImprovement
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Math115.IdealImprovement OAI.ContingencyTables.CompletionCounts
open OAI.ContingencyTables OAI.CommonBasesFPRAS CompletionCounts SmallGraphProfiles Math115.IdealOracleScales Math115.PhysicalFullVariance Math115.PhysicalRepairRefinement SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres FirstPaperProfiles FirstPaperPhysicalMarginal PaddedCompletions SmallContextEnumeration RowMajorEnumeration FiniteExposureVariance IntegerWeightedTransport Math115.ReducedSmallChain Math115.ReducedAllSmallChain OAI.ContingencyTables.CompletionTranslation in
theorem solution {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (r : I → ℕ) (c : J → ℕ) (htotal : ∑ i, r i = ∑ j, c j) (H : FastStates r c → ℝ) :
    (fastFeasibleChain r c htotal).variance H ≤
      ((152 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^5) *
        (fastFeasibleChain r c htotal).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  letI := Math115.PhysicalStateNonempty.states_nonempty r c 2 (100 * d^2) htotal
  exact fastSelectedChain_poincare r c H
