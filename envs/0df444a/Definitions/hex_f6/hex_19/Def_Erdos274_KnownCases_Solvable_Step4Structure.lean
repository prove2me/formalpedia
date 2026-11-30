-- Prove2me | Definitions.hex_f6.hex_19.Def_Erdos274_KnownCases_Solvable_Step4Structure
-- name    : Erdos274_KnownCases_Solvable_Step4Structure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T13:00:00.49812+00:00
-- url     : https://prove2.me/theorems/f619328a-e148-4032-a120-1c102a072f0f
-- title:
--   Step4 Structure
-- statement:
--   Definitions and structural lemmas for Step4 Structure, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Structure.lean

module
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Mathlib.GroupTheory.Sylow
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace Step4Structure
open CyclotomicBlock
universe u
variable {G : Type u} [Group G] [Finite G]
end Step4Structure
end Erdos274


