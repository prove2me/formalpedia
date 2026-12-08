-- Prove2me | solution 3 for AaronsonAmbainis.Row.chi_eq_prod_sgn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:01:47.700114+00:00
-- url     : https://prove2.me/submissions/a073bb89-ecbf-44bf-a870-dea492280e30

import Definitions.hex_9c.hex_a5.Def_AaronsonAmbainis_RowDefs
import Definitions.hex_32.hex_66.Def_AaronsonAmbainis_Row_Chi
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Row
open Finset
variable {ι : Type*}
theorem solution (T : Finset ι) (x : Cube ι) : chi T x = ∏ i ∈ T, sgn (x i) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold chi; try unfold sgn; first | rfl | ring | abel | norm_num | simp_all | grind)
