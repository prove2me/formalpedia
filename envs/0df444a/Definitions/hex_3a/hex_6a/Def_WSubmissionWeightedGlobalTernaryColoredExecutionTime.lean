-- Prove2me | Definitions.hex_3a.hex_6a.Def_WSubmissionWeightedGlobalTernaryColoredExecutionTime
-- name    : WSubmissionWeightedGlobalTernaryColoredExecutionTime
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:47:29.203208+00:00
-- url     : https://prove2.me/theorems/3a6ab2e9-4aca-5c5e-8fba-7bb078dd92f6
-- title:
--   W module Submission.Weighted.Global.TernaryColoredExecutionTime
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_63.hex_57.Def_WSubmissionWeightedGlobalTernaryColoredRuntimeCertificate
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
namespace ThreeSum.WeightedGlobalColoredExecutionTime
open Light WeightedGlobalConcreteProfile WeightedGlobalColoredLoopSetup
variable {κ : ℕ}
set_option maxHeartbeats 1000000

theorem empty_metadata (n U : ℕ) : WeightedGlobalPreparedOriginals.Metadata n U [] [] [] := by
  refine ⟨by simp,by simp,by simp,by simp,by simp,by simp,?_,?_⟩
  all_goals intro i;exact Fin.elim0 i

/-- The driver can pay for the first call and its branch before the
normalization output lists are known. -/
theorem preparation (P : Profile κ) (n free menu c : ℕ) (μ : ℕ→ℤ)
    [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]
    (hcutoff : P.cutoff≤n) :
    LightWeightedGlobalColorPreparationProof.time n (J P n) (n^κ)+10000≤P.colorTime n := by
  have hh:=WeightedGlobalColoredRuntimeCertificate.body_time_le P n free menu c [] [] [] μ
    (empty_metadata n (n^κ)) (P.inputGuards n hcutoff)
  dsimp only at hh
  omega

end ThreeSum.WeightedGlobalColoredExecutionTime
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


