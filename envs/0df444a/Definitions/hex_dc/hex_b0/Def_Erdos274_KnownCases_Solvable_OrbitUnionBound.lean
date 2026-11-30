-- Prove2me | Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
-- name    : Erdos274_KnownCases_Solvable_OrbitUnionBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:55:13.893534+00:00
-- url     : https://prove2.me/theorems/dcb0621f-89d3-42bf-a5fe-cfb5921ede56
-- title:
--   Orbit Union Bound
-- statement:
--   Definitions and structural lemmas for Orbit Union Bound, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
section Helpers
end Helpers
section Label
variable (H : Subgroup G)
noncomputable def orbitBase (ω : Ω) : Ω :=
  (Quotient.mk (orbitRel H Ω) ω).out
lemma orbitBase_mem (ω : Ω) : orbitBase H ω ∈ orbit H ω :=
  Quotient.mk_out (s := orbitRel H Ω) ω
lemma exists_smul_orbitBase (ω : Ω) : ∃ h : H, h • orbitBase H ω = ω :=
  mem_orbit_symm.mp (orbitBase_mem H ω)
noncomputable def orbitLift (ω : Ω) : H := (exists_smul_orbitBase H ω).choose
variable (L : Subgroup G) [hN : (L.subgroupOf H).Normal]
open Classical in
/-- The label of a point in `H ⧸ L`. -/
noncomputable def orbitLabel (ω : Ω) : H ⧸ L.subgroupOf H :=
  if H ⊓ stabilizer G (orbitBase H ω) ≤ L then (orbitLift H ω : H ⧸ L.subgroupOf H)
  else 1
variable {H L}
end Label
section Step
variable {H L : Subgroup G} [hN : (L.subgroupOf H).Normal]
end Step
end Erdos274


