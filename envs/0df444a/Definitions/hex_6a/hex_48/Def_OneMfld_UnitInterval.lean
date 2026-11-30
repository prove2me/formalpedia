-- Prove2me | Definitions.hex_6a.hex_48.Def_OneMfld_UnitInterval
-- name    : OneMfld_UnitInterval
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:37:01.935811+00:00
-- url     : https://prove2.me/theorems/6a487bf0-f2ba-54e0-b8a1-4e82c77b3260
-- title:
--   Unit Interval
-- statement:
--   Definitions and structural lemmas for Unit Interval, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/UnitInterval.lean

import Mathlib
set_option autoImplicit true
def UnitInterval : Set Real := { x : Real | 0 ≤ x ∧ x ≤ 1 }
lemma UnitInterval_eq_Icc : UnitInterval = Set.Icc (0 : Real) 1 := rfl
lemma isCompact_UnitInterval : IsCompact UnitInterval := by
  rw [UnitInterval_eq_Icc]
  exact isCompact_Icc
instance : CompactSpace UnitInterval :=
  isCompact_iff_compactSpace.mp isCompact_UnitInterval
instance : Nonempty UnitInterval :=
  ⟨⟨0, le_refl 0, zero_le_one⟩⟩


