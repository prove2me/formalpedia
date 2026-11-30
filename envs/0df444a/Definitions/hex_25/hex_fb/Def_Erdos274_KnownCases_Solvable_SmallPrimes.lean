-- Prove2me | Definitions.hex_25.hex_fb.Def_Erdos274_KnownCases_Solvable_SmallPrimes
-- name    : Erdos274_KnownCases_Solvable_SmallPrimes
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:08:05.781646+00:00
-- url     : https://prove2.me/theorems/25fb3804-eb24-5fd5-b750-1f9240dc6ed9
-- title:
--   Small Primes
-- statement:
--   Definitions and structural lemmas for Small Primes, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SmallPrimes.lean

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Lean.Elab.Tactic.Omega
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace Step4
open QuotientShadow SevenJoin ExpWeight ApexCharging DivisorWeight PrimeOrder
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] {κ : Type v} [Fintype κ]
end Step4
end Erdos274


