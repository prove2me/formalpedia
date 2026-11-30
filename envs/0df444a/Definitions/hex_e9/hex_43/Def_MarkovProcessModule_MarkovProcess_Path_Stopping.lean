-- Prove2me | Definitions.hex_e9.hex_43.Def_MarkovProcessModule_MarkovProcess_Path_Stopping
-- name    : MarkovProcessModule_MarkovProcess_Path_Stopping
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-27T19:36:32.234736+00:00
-- url     : https://prove2.me/theorems/e9434616-7109-415a-9bd7-937f88a4dde5
-- title:
--   MarkovProcess.Path.Stopping
-- statement:
--   # Deterministic stopping of continuous paths
--
--   This file defines stopping a continuous path at a fixed deterministic time. It proves only
--   topological and Borel-measurability properties of this operation; it introduces no stopping
--   times or stochastic laws.
--
--   Complete pinned Lean module MarkovProcess.Path.Stopping by Scott Armstrong (Apache-2.0). Contains the original definitions, instances, theorems and proofs in their original declaration order. Only local MarkovProcess import directives have been rewritten for Prove2Me; source mathematical declarations are unchanged. The bundle must pass Prove2Me's remote compiler before it can be used as a dependency.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/blob/1f8060caa137731fa08029592019eeaf9d997fe5/MarkovProcess/Path/Stopping.lean

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
import Definitions.hex_0b.hex_12.Def_MarkovProcessModule_MarkovProcess_Path_Basic

/-!
# Deterministic stopping of continuous paths

This file defines stopping a continuous path at a fixed deterministic time. It proves only
topological and Borel-measurability properties of this operation; it introduces no stopping
times or stochastic laws.
-/

namespace MarkovProcess

namespace ContinuousPath

variable {alpha : Type*} [TopologicalSpace alpha]

/-- Clamp nonnegative time at the fixed deterministic time `T`. -/
def clampTime (T : NNReal) : C(NNReal, NNReal) where
  toFun t := min t T
  continuous_toFun := continuous_id.min continuous_const

@[simp]
theorem clampTime_apply (T t : NNReal) : clampTime T t = min t T := rfl

/-- A continuous path stopped at the fixed deterministic time `T`. -/
def stoppedPath (T : NNReal) (omega : ContinuousPath alpha) : ContinuousPath alpha :=
  omega.comp (clampTime T)

@[simp]
theorem stoppedPath_apply (T : NNReal) (omega : ContinuousPath alpha) (t : NNReal) :
    stoppedPath T omega t = omega (min t T) :=
  rfl

@[simp]
theorem stoppedPath_apply_of_le (T : NNReal) (omega : ContinuousPath alpha) (t : NNReal)
    (ht : t ≤ T) : stoppedPath T omega t = omega t := by
  rw [stoppedPath_apply, min_eq_left ht]

@[simp]
theorem stoppedPath_apply_of_ge (T : NNReal) (omega : ContinuousPath alpha) (t : NNReal)
    (ht : T ≤ t) : stoppedPath T omega t = omega T := by
  rw [stoppedPath_apply, min_eq_right ht]

/-- Every path stopped at a deterministic time is continuous in time. -/
theorem continuous_stoppedPath (T : NNReal) (omega : ContinuousPath alpha) :
    Continuous (stoppedPath T omega) :=
  (stoppedPath T omega).continuous

/-- Stopping at a fixed deterministic time is continuous in the compact-open topology. -/
theorem continuous_stoppedPath_operator (T : NNReal) :
    Continuous (stoppedPath (alpha := alpha) T) :=
  ContinuousMap.continuous_precomp (clampTime T)

/-- Stopping at a fixed deterministic time is Borel measurable. -/
theorem measurable_stoppedPath_operator (T : NNReal) :
    @Measurable (ContinuousPath alpha) (ContinuousPath alpha)
      (borel (ContinuousPath alpha)) (borel (ContinuousPath alpha))
      (stoppedPath (alpha := alpha) T) :=
  (continuous_stoppedPath_operator T).borel_measurable

/-- Successive deterministic stops combine by taking the earlier stopping time. -/
@[simp]
theorem stoppedPath_stoppedPath (S T : NNReal) (omega : ContinuousPath alpha) :
    stoppedPath S (stoppedPath T omega) = stoppedPath (min S T) omega := by
  apply ContinuousMap.ext
  intro t
  simp only [stoppedPath_apply, min_assoc]

end ContinuousPath

end MarkovProcess


