-- Prove2me | Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
-- name    : Erdos274_KnownCases_Solvable_Step4Closure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T13:38:30.886449+00:00
-- url     : https://prove2.me/theorems/91d3a9cb-112d-53e0-af87-667b13905b8e
-- title:
--   Step4 Closure
-- statement:
--   Definitions and structural lemmas for Step4 Closure, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v
section Abstract
variable {ι κ α : Type*} [Fintype ι]
end Abstract
section Constants
end Constants
section Join
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
end Join
end Step4Closure
end Erdos274


