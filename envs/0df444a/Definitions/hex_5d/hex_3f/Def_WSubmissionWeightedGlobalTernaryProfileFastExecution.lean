-- Prove2me | Definitions.hex_5d.hex_3f.Def_WSubmissionWeightedGlobalTernaryProfileFastExecution
-- name    : WSubmissionWeightedGlobalTernaryProfileFastExecution
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:57:55.224246+00:00
-- url     : https://prove2.me/theorems/5d3f107e-5e1b-513c-971f-61b8e0bd2c2a
-- title:
--   W module Submission.Weighted.Global.TernaryProfileFastExecution
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_ee.hex_a9.Def_WSubmissionWeightedGlobalTernaryProfileRuntime
import Definitions.hex_80.hex_b1.Def_WSubmissionWeightedGlobalTernaryColoredExecution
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
namespace ThreeSum.WeightedGlobalConcreteProfile.Profile
open Light LightWeightedGlobalFastProgramProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
variable {κ : ℕ}

/-- Every coloring invokes the literal proved colored solver on the actual
global backend, input segment, and six-cell coloring record. -/
theorem fastExecution (P : Profile κ) :
    TernarySolverEndBridge.FastExecution P.program P.main κ P.cutoff P.fastTime P.need :=by
  intro lim src n free depth x μ hcutoff hn hsrc hneed hinput hbound
  have hrun:=WeightedGlobalFastProgramResources.meets_of_color
    (colorMain:=WeightedGlobalExecutable.colorMain (p:=P.p) P.K)
    (colorTime:=P.colorTime n) P.color P.colorNeed x μ
    P.M_gt_one P.radix_gt_one hn (by omega) hneed
    (fun c hc ν₀ hreceipt i hi ν hkeep hfields dd hd =>
      WeightedGlobalColoredExecution.meets P x μ ν₀ ν hi hcutoff hsrc hreceipt hkeep hfields hd hinput hbound)
  simpa only [Profile.program,WeightedGlobalExecutable.program,Profile.main,WeightedGlobalExecutable.main,
    LightWeightedGlobalFastProgram.mainEntry,Profile.color,WeightedGlobalExecutable.color_length,Profile.fastTime] using hrun

end ThreeSum.WeightedGlobalConcreteProfile.Profile
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


