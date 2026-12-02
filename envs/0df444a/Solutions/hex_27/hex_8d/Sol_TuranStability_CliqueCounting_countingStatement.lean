-- Prove2me | solution 1 for TuranStability.CliqueCounting.countingStatement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T10:48:24.38271+00:00
-- url     : https://prove2.me/submissions/1a7f1580-21db-4a51-84fa-9c484ea5bf38

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Theorems.hex_74.hex_11.Thm_TuranStability_CliqueCounting_countingStatement_of_le_one
public import Theorems.hex_14.hex_4f.Thm_TuranStability_CliqueCounting_countingStatement_succ

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace CliqueCounting
theorem _root_.solution (r : ℕ) : CountingStatement G r := by
  rcases Nat.lt_or_ge r 1 with hr | hr
  · exact countingStatement_of_le_one G (by omega)
  induction r, hr using Nat.le_induction with
  | base => exact countingStatement_of_le_one G le_rfl
  | succ r hr ih => exact countingStatement_succ G hr ih
end CliqueCounting
