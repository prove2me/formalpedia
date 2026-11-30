-- Prove2me | Definitions.hex_ab.hex_73.Def_Erdos274_KnownCases_Solvable_Step4
-- name    : Erdos274_KnownCases_Solvable_Step4
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:09:21.372073+00:00
-- url     : https://prove2.me/theorems/ab73afbc-392d-4752-bbf3-6c3a1961c117
-- title:
--   Step4
-- statement:
--   Definitions and structural lemmas for Step4, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4.lean

module
public import Definitions.hex_d1.hex_bc.Def_Erdos274_KnownCases_Solvable_SevenCB
public import Definitions.hex_f6.hex_19.Def_Erdos274_KnownCases_Solvable_Step4Structure
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Definitions.hex_25.hex_fb.Def_Erdos274_KnownCases_Solvable_SmallPrimes
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace Step4
open QuotientShadow SevenJoin ExpWeight ApexCharging DivisorWeight SevenClosure PrimeOrder
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] {κ : Type v} [Fintype κ]
end Step4
end Erdos274


