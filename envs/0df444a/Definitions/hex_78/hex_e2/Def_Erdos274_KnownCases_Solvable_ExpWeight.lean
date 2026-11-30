-- Prove2me | Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
-- name    : Erdos274_KnownCases_Solvable_ExpWeight
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:43:35.463807+00:00
-- url     : https://prove2.me/theorems/78e2abb0-ba37-495d-aa49-fc1b67cde3f7
-- title:
--   Exp Weight
-- statement:
--   Definitions and structural lemmas for Exp Weight, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
noncomputable def w (r : ι → ℝ≥0∞) (z : ι → ℕ) : ℝ≥0∞ := ∏ i, r i ^ z i
noncomputable def W (r : ι → ℝ≥0∞) (S : Set (ι → ℕ)) : ℝ≥0∞ :=
  ∑' z, S.indicator (w r) z
def shift (e : ι → ℕ) (S : Set (ι → ℕ)) : Set (ι → ℕ) := (· + e) '' S
variable {r : ι → ℝ≥0∞}
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
end ExpWeight
namespace SevenClosure
open Set ExpWeight
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
end SevenClosure
end Erdos274


