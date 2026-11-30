-- Prove2me | Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
-- name    : Erdos274_KnownCases_Solvable_ApexCharging
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:48:10.181287+00:00
-- url     : https://prove2.me/theorems/c9eb148e-c6a2-4302-b0b3-db61611e84be
-- title:
--   Apex Charging
-- statement:
--   Definitions and structural lemmas for Apex Charging, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
abbrev up (H : Set (ι → ℕ)) : Set (ι → ℕ) := upperClosure H
def defect (U : Set (ι → ℕ)) (e f : ι → ℕ) : Set (ι → ℕ) :=
  (shift e U ∩ shift f U) \ shift (e + f) U
variable [DecidableEq ι] {i j : ι} {t : ℕ}
variable [Fintype ι]
end ApexCharging
end Erdos274


