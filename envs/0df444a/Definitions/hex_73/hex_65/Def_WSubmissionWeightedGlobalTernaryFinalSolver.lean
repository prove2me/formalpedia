-- Prove2me | Definitions.hex_73.hex_65.Def_WSubmissionWeightedGlobalTernaryFinalSolver
-- name    : WSubmissionWeightedGlobalTernaryFinalSolver
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:58:28.164959+00:00
-- url     : https://prove2.me/theorems/7365a9c2-0ee3-5006-b1c3-3189e507a42f
-- title:
--   W module Submission.Weighted.Global.TernaryFinalSolver
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_5d.hex_3f.Def_WSubmissionWeightedGlobalTernaryProfileFastExecution
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_aa.hex_4a.Def_WSubmissionThreeSumApspLangLibLogs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum
open Light WeightedGlobalConcreteProfile

/-- The concrete hybrid executable solves the original distinct-position
task at every input size and supplied magnitude bound. -/
theorem weighted_ternary_hybrid_solves {κ : ℕ} (P : Profile κ) :
    Solves s3Task P.hybridProgram P.hybridMain P.hybridTime P.hybridNeed :=
  TernarySolverEndBridge.hybrid_solves P.fastExecution

/-- The original deterministic word-RAM benchmark, for every fixed
polynomial magnitude exponent, at the exact rational exponent 19202794081847423/10000000000000000. -/
theorem weighted_solved_in_target_time :
    EndStatement.ThreeSum.SolvedInTime (19202794081847423/10000000000000000 : Rat) := by
  apply TernaryEndBridge.endStatement_of_solvers (by norm_num : (0:ℚ)≤19202794081847423/10000000000000000)
  intro κ
  let P:=profile κ
  exact ⟨P.hybridProgram,P.hybridMain,P.hybridTime,P.hybridNeed,
    weighted_ternary_hybrid_solves P,P.hybrid_polyNeed,by simpa only [Rat.cast_div,Rat.cast_ofNat] using P.hybrid_time_target⟩

end ThreeSum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


