-- Prove2me | Definitions.hex_15.hex_fb.Def_WSubmissionWeightedGlobalLightTernaryPostSelectionClosed
-- name    : WSubmissionWeightedGlobalLightTernaryPostSelectionClosed
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:41:39.83542+00:00
-- url     : https://prove2.me/theorems/15fb551e-9288-5663-83e9-8fb5b2bdb424
-- title:
--   W module Submission.Weighted.Global.LightTernaryPostSelectionClosed
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_8c.hex_38.Def_WSubmissionWeightedGlobalLightTernaryPostSelection
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Both final callers have fixed program text; compact counts and all input
and workspace pointers are runtime data, including zero-initialized counts. -/
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
namespace ThreeSum.LightWeightedGlobalCompactReporter
open Light TernaryMomentSchedule

def closedProgram (xl yl zl xr yr zr : List ℤ) (H : ℕ) : Program :=
  LightWeightedGlobalMomentReporter.closedProgram xl yl zl xr yr zr H++
    [body (139*(channels (2*H+1)).length+6)]

theorem program_eq_closed {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ) :
    program S H = closedProgram S.left.xs S.left.ys S.left.zs S.right.xs S.right.ys S.right.zs H := by
  unfold program closedProgram
  rw [LightWeightedGlobalMomentReporter.program_eq_closed,LightWeightedGlobalMomentReporter.driver_length]

end ThreeSum.LightWeightedGlobalCompactReporter

namespace ThreeSum.LightWeightedGlobalPostSelection
open Light TernaryMomentSchedule

def closedProgram (xl yl zl xr yr zr : List ℤ) (H : ℕ) : Program :=
  ReportingHostRelocation.program LightOriginalSurvivorPair.program
    (LightWeightedGlobalCompactReporter.closedProgram xl yl zl xr yr zr H)++
      [body (9+(139*(channels (2*H+1)).length+7))]

theorem program_eq_closed {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ) :
    program S H = closedProgram S.left.xs S.left.ys S.left.zs S.right.xs S.right.ys S.right.zs H := by
  unfold program libraries closedProgram
  rw [LightWeightedGlobalCompactReporter.program_eq_closed,LightWeightedGlobalMomentReporter.program_length]

@[simp] theorem libraries_length {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ) :
    (libraries S H).length = 139*(channels (2*H+1)).length+17 := by
  have hp : LightOriginalSurvivorPair.program.length = 9 := rfl
  simp [libraries,ReportingHostRelocation.program,LightWeightedGlobalCompactReporter.program,hp] <;> omega

@[simp] theorem program_length {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ) :
    (program S H).length = 139*(channels (2*H+1)).length+18 := by
  simp [program]

@[simp] theorem args_length {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (c : LightOriginalSurvivorPair.Layout) (scratch matrix : ℕ) :
    (args S c scratch matrix).length = 148 := rfl

/-- Every compact count in the input frame is a literal zero; the program
loads its actual values only after the original-source cleanup has run. -/
theorem input_counts_zero {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (c : LightOriginalSurvivorPair.Layout) (scratch matrix : ℕ) :
    (args S c scratch matrix).getD 34 0 = 0 ∧
    (args S c scratch matrix).getD 36 0 = 0 ∧
    (args S c scratch matrix).getD 53 0 = 0 ∧
    (args S c scratch matrix).getD 76 0 = 0 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem time_bound {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ)
    (c : LightOriginalSurvivorPair.Layout) (keysB keysC : ℕ → ℕ) :
    time S H c keysB keysC ≤ LightWeightedGlobalMomentReporter.time S H+280*(c.nB+c.nC)+2440+
      ((TernaryOriginalCollisions.collisionPairs (fun i : Fin c.nB => keysB i.val)).card+
       (TernaryOriginalCollisions.collisionPairs (fun i : Fin c.nC => keysC i.val)).card)*
        (c.nA*(120*c.L+330)+300) := by
  have ht := LightOriginalSurvivorPair.time_bound keysB keysC c.nA c.nB c.nC c.L
  unfold time LightWeightedGlobalCompactReporter.time
  omega

end ThreeSum.LightWeightedGlobalPostSelection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


