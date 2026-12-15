-- Prove2me | Definitions.hex_d9.hex_90.Def_WSubmission
-- name    : WSubmission
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-15T00:00:09.689836+00:00
-- url     : https://prove2.me/theorems/d990c3d9-6707-5780-90a2-f29e60344948
-- title:
--   W module Submission
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_73.hex_65.Def_WSubmissionWeightedGlobalTernaryFinalSolver
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_aa.hex_4a.Def_WSubmissionThreeSumApspLangLibLogs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see UPSTREAM.md.
Modified for the new 3SUM exponent by changing the weighted-cache parameters,
scaling the integer weights and block lengths, and adapting the runtime proof.
Based on mvp593/math at bca770d235e891cfa4f7e40911107f7daeb7d502,
Wang Jiong-han's weighted cache and interval tools, the ternary construction
of c0ldzy17 and floration, and work by Joshua Wharton and Hrishik Sai Bojnal.
The original benchmark is by Anthropic, based on Alman and Vassilevska Williams.
-/

namespace ThreeSum
open Light WeightedGlobalConcreteProfile

/-- Any positive rational slack over the internal runtime exponent suffices. -/
theorem weighted_solved_above_internal (r : ℚ)
    (hr : (1920279408184742288378697551909589122 / 1000000000000000000000000000000000000 : ℚ) < r) :
    EndStatement.ThreeSum.SolvedInTime r := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr.le
  apply TernaryEndBridge.endStatement_of_solvers hr0
  intro κ
  let P := profile κ
  refine ⟨P.hybridProgram, P.hybridMain, P.hybridTime, P.hybridNeed,
    weighted_ternary_hybrid_solves P, P.hybrid_polyNeed, ?_⟩
  apply TernaryHybridCosts.timeUpTo_eventually P.fast_powerBound
  · norm_num [WeightedGlobalActualColoredRuntime.exponent]
  · unfold WeightedGlobalActualColoredRuntime.exponent
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hr

end ThreeSum
/-- Mission specialization at 19202794081847461/10^16 by rational arithmetic. Internal threshold 1920279408184742288378697551909589122/10^36; campaign target 1.920279408184 is strictly smaller and not claimed. -/
theorem ThreeSum.mission_bound :
    EndStatement.ThreeSum.SolvedInTime (19202794081847461 / 10000000000000000 : ℚ) :=
  ThreeSum.weighted_solved_above_internal _ (by norm_num)


