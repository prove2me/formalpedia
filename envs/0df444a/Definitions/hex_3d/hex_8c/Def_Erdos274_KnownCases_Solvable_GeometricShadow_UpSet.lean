-- Prove2me | Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
-- name    : Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:48:57.854932+00:00
-- url     : https://prove2.me/theorems/3d8c1ae2-5a3b-4c84-b34c-e6040656b9c5
-- title:
--   Up Set
-- statement:
--   Definitions and structural lemmas for Up Set, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/GeometricShadow/UpSet.lean

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.NumberTheory.Divisors
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace GeometricShadow
open Finset
open Classical in
/-- The event `Z ∈ U` of §9.22 §2, realised on the sample space `r.divisors`:
those `d ∣ r` dividing one of the shadow sizes `s ∈ S`. -/
noncomputable def upSet (r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  r.divisors.filter fun d ↦ ∃ s ∈ S, d ∣ s
end GeometricShadow
end Erdos274


