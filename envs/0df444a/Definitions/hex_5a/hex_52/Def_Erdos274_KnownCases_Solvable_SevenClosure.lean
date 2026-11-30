-- Prove2me | Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
-- name    : Erdos274_KnownCases_Solvable_SevenClosure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:54:00.749054+00:00
-- url     : https://prove2.me/theorems/5a52dd47-6fd7-4f59-bf05-469887610204
-- title:
--   Seven Closure
-- statement:
--   Definitions and structural lemmas for Seven Closure, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenClosure.lean

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace SevenClosure
open Set ExpWeight ApexCharging
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
variable [DecidableEq ι]
end SevenClosure
end Erdos274


