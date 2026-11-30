-- Prove2me | solution 1 for NUS.isub_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:03:38.304294+00:00
-- url     : https://prove2.me/submissions/b38bdb0f-bf49-49ec-ab94-51f442ae334e

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
namespace NUS
theorem _root_.solution {α : Type*} [DecidableEq α] (a b k : α) :
    isub a b k = (if k = a then (1 : ℤ) else 0) - if k = b then (1 : ℤ) else 0 := by
  rw [isub, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
end NUS
