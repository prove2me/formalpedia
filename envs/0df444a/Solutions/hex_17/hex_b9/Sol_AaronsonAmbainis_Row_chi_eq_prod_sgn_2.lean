-- Prove2me | solution 2 for AaronsonAmbainis.Row.chi_eq_prod_sgn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:30:50.424339+00:00
-- url     : https://prove2.me/submissions/eb7d88a7-4e86-43df-bdaa-565ade11a046

import Definitions.hex_9c.hex_a5.Def_AaronsonAmbainis_RowDefs
import Definitions.hex_32.hex_66.Def_AaronsonAmbainis_Row_Chi
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Row
open Finset
variable {ι : Type*}
theorem solution (T : Finset ι) (x : Cube ι) : chi T x = ∏ i ∈ T, sgn (x i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
