-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sum_antidiagonal_choose_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:31:34.23114+00:00
-- url     : https://prove2.me/submissions/662d54b1-a822-4680-a579-9848aee44ee5

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (j : ℕ) :
    ∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ) = 2 ^ j := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact_mod_cast Nat.sum_range_choose j
end GroundTheory.Automorphic.Sobolev
