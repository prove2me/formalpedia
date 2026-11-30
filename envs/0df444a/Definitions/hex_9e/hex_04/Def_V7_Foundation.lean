-- Prove2me | Definitions.hex_9e.hex_04.Def_V7_Foundation
-- name    : V7_Foundation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:09:51.528939+00:00
-- url     : https://prove2.me/theorems/9e045d03-1e93-5864-a561-200c49b0f3fc
-- title:
--   Foundation
-- statement:
--   Definitions and structural lemmas for Foundation, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Foundation.lean

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
set_option autoImplicit true
namespace V7
abbrev Point := O3.Point
abbrev PairOracle := O3.PairOracle
abbrev Observation := O3.Observation
abbrev pairing {d : ℕ} (x y : Point d) : ℝ := O3.pairing x y
noncomputable abbrev lpNorm (p : ℝ) {d : ℕ} (x : Point d) : ℝ := O3.lpNorm p x
noncomputable abbrev conjugateExponent (p : ℝ) : ℝ := O3.conjugateExponent p
structure MethodInput (d : ℕ) where
  p : ℝ
  eps : ℝ
  x0 : Point d
  z0 : Point d
  M0 : ℝ
structure PairRunResult (d : ℕ) where
  returned : Point d
  trace : List (Observation d)
def PairRunResult.postInitializationCallCount (run : PairRunResult d) : ℕ :=
  run.trace.length
def TraceExact (oracle : PairOracle d) (trace : List (Observation d)) : Prop :=
  ∀ obs ∈ trace, obs = oracle.observe obs.point
def WasQueried (trace : List (Observation d)) (x : Point d) : Prop :=
  ∃ obs ∈ trace, obs.point = x
def QueriedAt (trace : List (Observation d)) (k : ℕ) (x : Point d) : Prop :=
  ∃ obs, (trace.drop k).head? = some obs ∧ obs.point = x
def PairRunResult.returnedWasQueried (run : PairRunResult d) : Prop :=
  WasQueried run.trace run.returned
def MethodInput.toO3 (input : MethodInput d) : O3.MethodInput d :=
  ⟨input.p, input.eps, input.x0, input.z0, input.M0⟩
abbrev RuntimeMethodFamily := (d : ℕ) → O3.FirstOrderMethod d
def Executes (method : O3.FirstOrderMethod d) (input : MethodInput d)
    (oracle : PairOracle d) (run : PairRunResult d) : Prop :=
  ∃ (fuel : ℕ) (oldRun : O3.RunResult d),
    method.run oracle input.toO3 fuel = some oldRun ∧
    run.returned = oldRun.returned ∧ run.trace = oldRun.queries
def SecantInitialization (input : MethodInput d) (oracle : PairOracle d) : Prop :=
  input.z0 ≠ input.x0 ∧
  oracle.gradient input.z0 ≠ oracle.gradient input.x0 ∧
  input.M0 =
    lpNorm (conjugateExponent input.p)
      (oracle.gradient input.z0 - oracle.gradient input.x0) /
      lpNorm input.p (input.z0 - input.x0) ∧
  0 < input.M0
end V7


