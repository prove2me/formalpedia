-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise515.part1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:46:07.988995+00:00
-- url     : https://prove2.me/submissions/ec3d4a2a-8483-4d4b-a4b8-3e011e6ed4da

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
import Theorems.hex_cc.hex_b2.Thm_Scott1980_Neighborhood_Exercise515_arden

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise515
theorem _root_.solution (e e' : S) :
    lfpSet (fun w => ({e} : Set S) * w ∪ {e'}) = star ({e} : Set S) * {e'} := by
  have hG : (fun w => ({e} : Set S) * w ∪ {e'}) = G ({e} : Set S) {e'} := rfl
  rw [hG]; exact arden {e} {e'}
end Scott1980.Neighborhood.Exercise515
