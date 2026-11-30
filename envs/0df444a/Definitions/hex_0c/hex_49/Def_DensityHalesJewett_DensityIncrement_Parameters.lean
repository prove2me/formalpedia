-- Prove2me | Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
-- name    : DensityHalesJewett_DensityIncrement_Parameters
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:43:49.672576+00:00
-- url     : https://prove2.me/theorems/0c4947fc-289b-59c0-8d5c-f7425e02ff85
-- title:
--   Parameters
-- statement:
--   Definitions and structural lemmas for Parameters, from Gabriel Dahia (gdahia/DensityHalesJewett; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned The density Hales-Jewett theorem and Szemeredi's theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
open Combinatorics
open scoped BigOperators
namespace DensityHalesJewett
namespace Parameters
noncomputable def m₀ (k : ℕ) (δ : ℝ) : ℕ := by
  classical
  exact if h : 0 < δ ∧ HasDensityHJ k then
    Nat.succ <| Nat.find <| h.2 (δ / 4) (by linarith)
  else 1
noncomputable def θ (k : ℕ) (δ : ℝ) : ℝ :=
  (δ / 4) /
    (((k + 1 : ℕ) : ℝ) ^ m₀ k δ - (k : ℝ) ^ m₀ k δ)
noncomputable def η (k : ℕ) (δ : ℝ) : ℝ :=
  min (δ * θ k δ / 48) (min (θ k δ / 4) (δ / 6))
noncomputable def γ (k : ℕ) (δ : ℝ) : ℝ :=
  min (δ * η k δ ^ 2 / k) (min (η k δ ^ 2 / 2) (3 * η k δ))
end Parameters
end DensityHalesJewett


