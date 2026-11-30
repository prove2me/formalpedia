-- Prove2me | Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
-- name    : ALCS_Background_Semigroup
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:54:01.081557+00:00
-- url     : https://prove2.me/theorems/b8b53c52-f17f-529a-aecb-b94f8d6ddf66
-- title:
--   Semigroup
-- statement:
--   Definitions and structural lemmas for Semigroup, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean

module
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Filter Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
structure C0Semigroup (𝕜 : Type*) (X : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- the operators `T t` -/
  T : ℝ → X →L[𝕜] X
  /-- `T 0 = Id` -/
  T_zero : T 0 = ContinuousLinearMap.id 𝕜 X
  /-- `T (t + s) = T t ∘ T s` for `t, s ≥ 0` -/
  T_add : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → T (t + s) = (T t).comp (T s)
  /-- `T t y → y` as `t → 0⁺`, for every `y` -/
  T_cont : ∀ y : X, Tendsto (fun t => T t y) (nhdsWithin 0 (Set.Ici 0)) (𝓝 y)
namespace C0Semigroup
variable (S : C0Semigroup 𝕜 X)
end C0Semigroup


