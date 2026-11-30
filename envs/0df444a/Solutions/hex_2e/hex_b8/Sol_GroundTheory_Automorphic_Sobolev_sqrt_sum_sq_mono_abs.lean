-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_mono_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:05:16.608037+00:00
-- url     : https://prove2.me/submissions/26116d05-c3e7-46b7-bd08-3a194187fed2

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {x y : ι → ℝ} (h : ∀ i, |x i| ≤ y i) :
    Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt (∑ i, y i ^ 2) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← sq_abs (x i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
end GroundTheory.Automorphic.Sobolev
