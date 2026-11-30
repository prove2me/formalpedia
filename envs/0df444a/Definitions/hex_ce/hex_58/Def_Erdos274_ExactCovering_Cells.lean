-- Prove2me | Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
-- name    : Erdos274_ExactCovering_Cells
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:44:55.97728+00:00
-- url     : https://prove2.me/theorems/ce58aa3e-857d-4762-b9db-1305bb73a735
-- title:
--   Cells
-- statement:
--   Definitions and structural lemmas for Cells, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cells.lean

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Card
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
open Finset
open scoped Pointwise
universe u v
namespace NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable (C : Group.ExactCovering G ι)
end NormaliserSlice
namespace MassForm
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι)
open Classical in
/-- The cell `gᵢ Hᵢ` as a finset. -/
noncomputable def cell (i : ι) : Finset G :=
  univ.filter fun x ↦ x ∈ C.reps i • (C.parts i : Set G)
end MassForm
namespace QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι)
open Classical in
/-- The points of the cells of the parts in `T`. -/
noncomputable def ptsOf (T : Finset ι) : Finset G := T.biUnion (MassForm.cell C)
end QuotientShadow
end Erdos274


