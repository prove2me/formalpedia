-- Prove2me | Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
-- name    : ALCS_Background_Phillips
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:53:57.34913+00:00
-- url     : https://prove2.me/theorems/3c0e613e-aceb-5c29-b2c4-edf1492109cd
-- title:
--   Phillips
-- statement:
--   Definitions and structural lemmas for Phillips, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean

module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
namespace Phillips
attribute [local instance] Classical.propDecidable
abbrev Linfty (𝕜 : Type*) [RCLike 𝕜] := BoundedContinuousFunction ℕ 𝕜
variable {𝕜 : Type*} [RCLike 𝕜]
def chi (S : Set ℕ) : Linfty 𝕜 :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k => if k ∈ S then (1 : 𝕜) else 0) 1
    (by
      intro k
      by_cases hk : k ∈ S <;> simp [hk])
def e (k : ℕ) : Linfty 𝕜 := chi {k}
end Phillips
namespace Phillips
open Filter
open scoped BigOperators Topology
variable {𝕜 : Type*} [RCLike 𝕜]
noncomputable def phase (z : 𝕜) : 𝕜 := (‖z‖ : 𝕜) / z
noncomputable def finiteVector (s : Finset ℕ) (c : ℕ → 𝕜) : Linfty 𝕜 :=
  ∑ k ∈ s, c k • e k
end Phillips
namespace Phillips
open Filter
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
end Phillips


