-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise515.kpow_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:19:42.064954+00:00
-- url     : https://prove2.me/submissions/01b757ef-6dc2-44ee-90b7-cddbe40201d7

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise515
theorem _root_.solution (z : Set S) : kpow z 0 = 1 := rfl
end Scott1980.Neighborhood.Exercise515
