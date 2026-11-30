-- Prove2me | Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
-- name    : Erdos274_KnownCases_Solvable_SevenInstance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T13:01:03.28456+00:00
-- url     : https://prove2.me/theorems/939797b0-8568-4e23-b68a-0d9431b5e4f8
-- title:
--   Seven Instance
-- statement:
--   Definitions and structural lemmas for Seven Instance, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenInstance.lean

module
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace SevenInstance
open Set ExpWeight ApexCharging SevenClosure DivisorWeight
open scoped ENNReal NNReal
def q : Fin 4 → ℕ := ![2, 3, 5, 7]
end SevenInstance
end Erdos274


