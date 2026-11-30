-- Prove2me | solution 1 for NUS.isub_ne_zero_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:09:44.400145+00:00
-- url     : https://prove2.me/submissions/87ba5787-e773-4f3c-8cd5-d3804121993b

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Theorems.hex_36.hex_92.Thm_NUS_isub_apply

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
namespace NUS
theorem _root_.solution {α : Type*} [DecidableEq α] {a b k : α}
    (h : isub a b k ≠ 0) : k = a ∨ k = b := by
  rw [isub_apply] at h
  by_cases ha : k = a
  · exact Or.inl ha
  by_cases hb : k = b
  · exact Or.inr hb
  simp [ha, hb] at h
end NUS
