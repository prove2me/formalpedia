-- Prove2me | Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
-- name    : TuranStability_Furedi
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T10:46:14.418579+00:00
-- url     : https://prove2.me/theorems/3e649fc4-933a-54c6-b0f4-55b82a9005ef
-- title:
--   Furedi
-- statement:
--   Definitions and structural lemmas for Furedi, from Juan Pablo Traverso Gianini (jtraverso/turan-stability; see pinned Apache-2.0 LICENSE and source headers)'s pinned Furedi's stability theorem and the Erdos-Simonovits stability theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Fintype SimpleGraph
namespace Furedi
variable {V : Type*} [Fintype V]
section Aux
variable {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
def lhsCount (S : Finset W) (f : W → ℕ) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ S, ((if G.Adj u v then 1 else 0) + (if G.Adj u v ∧ f u = f v then 1 else 0))
def rhsCount (S : Finset W) (f : W → ℕ) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ S, if f u ≠ f v then 1 else 0
end Aux
end Furedi


