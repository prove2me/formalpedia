-- Prove2me | Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
-- name    : Erdos274_KnownCases_Solvable_Step4Criterion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:55:21.216804+00:00
-- url     : https://prove2.me/theorems/a0508fe0-3b9a-4d4c-ad93-a6130b5ddc42
-- title:
--   Step4 Criterion
-- statement:
--   Definitions and structural lemmas for Step4 Criterion, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace Step4Criterion
open Finset PrimeOrder
def step4Crit (p : ℕ) : Prop := piBelow p * (sOrd p + 1 / ((p : ℚ) - 1)) < 1
end Step4Criterion
end Erdos274


