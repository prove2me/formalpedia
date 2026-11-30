-- Prove2me | solution 1 for NUS.departing_classification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:31:29.716034+00:00
-- url     : https://prove2.me/submissions/a01f2921-82b1-428f-ba84-a7d902c58415

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_8d.hex_a5.Thm_NUS_departingLive_unit_of_mem_right
import Theorems.hex_70.hex_76.Thm_NUS_departingLive_unit_of_mem_left

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} [DecidableEq V]
    (i j : V) (ν : Multiset V) (hcard : ν.card ≤ 2) (hne : ν ≠ {i, j}) :
    IsUnitRelation (departingLive i j ν) ∨
      IsEasyDeparture i j ν ∨ IsProperDeparture i j ν := by
  by_cases hi : i ∈ ν
  · exact Or.inl (departingLive_unit_of_mem_left i j ν hcard hi hne)
  by_cases hj : j ∈ ν
  · exact Or.inl (departingLive_unit_of_mem_right i j ν hcard hj hne)
  right
  rcases lt_or_eq_of_le hcard with hlt | heq
  · exact Or.inl ⟨hi, hj, by omega⟩
  · exact Or.inr ⟨hi, hj, heq⟩
end NUS
