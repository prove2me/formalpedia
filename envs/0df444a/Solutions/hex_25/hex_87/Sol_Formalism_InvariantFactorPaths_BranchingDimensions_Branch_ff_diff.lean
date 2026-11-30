-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.BranchingDimensions.Branch.ff_diff
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:34:40.570717+00:00
-- url     : https://prove2.me/submissions/26bb9d7e-b1e8-432d-b130-cf4ddefa949a

import Definitions.hex_2f.hex_c2.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_StatementT
import Definitions.hex_b4.hex_58.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_Branch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.BranchingDimensions
open Formalism.InvariantFactorPaths.BranchingDimensions.Branch
namespace Formalism.InvariantFactorPaths.BranchingDimensions.Branch
theorem _root_.solution (j : ℕ) (x : ℝ) : ff (j + 1) (x + 1) - ff (j + 1) x = ((j : ℝ) + 1) * ff j x := by
  have h1 : ff (j + 1) (x + 1) = (x + 1) * ff j x := by
    unfold ff
    rw [Finset.prod_range_succ']
    rw [mul_comm]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun k _ => ?_
      push_cast; ring
  have h2 : ff (j + 1) x = ff j x * (x - j) := by
    unfold ff
    rw [Finset.prod_range_succ]
  rw [h1, h2]; ring
end Formalism.InvariantFactorPaths.BranchingDimensions.Branch
