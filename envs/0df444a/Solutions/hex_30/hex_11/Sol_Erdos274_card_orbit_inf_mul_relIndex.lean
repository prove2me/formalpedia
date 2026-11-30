-- Prove2me | solution 1 for Erdos274.card_orbit_inf_mul_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:50.660816+00:00
-- url     : https://prove2.me/submissions/7fdedf7b-005d-41a7-8385-3206c402cdf8

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_5e.hex_82.Thm_Erdos274_ncard_orbit_subgroup

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
namespace Erdos274
theorem _root_.solution (K L : Subgroup G) (x : Ω) :
    (orbit (K ⊓ L : Subgroup G) x).ncard * L.relIndex K =
      L.relIndex (stabilizer G x ⊓ K) * (orbit K x).ncard := by
  rw [ncard_orbit_subgroup, ncard_orbit_subgroup]
  have h1 := Subgroup.relIndex_inf_mul_relIndex (stabilizer G x) L K
  have h2 := Subgroup.relIndex_inf_mul_relIndex L (stabilizer G x) K
  rw [inf_comm L K, inf_comm (stabilizer G x) L] at *
  rw [h1, ← h2]
end Erdos274
