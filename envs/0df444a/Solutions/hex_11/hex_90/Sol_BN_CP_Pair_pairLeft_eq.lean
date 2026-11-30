-- Prove2me | solution 1 for BN.CP.Pair.pairLeft_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:50:34.419125+00:00
-- url     : https://prove2.me/submissions/2774aca2-b345-4a6d-9d24-8f31f89d90e1

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_fb.hex_46.Thm_BN_sub_single_apply


set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution (p : n → ℝ) {i j : n} (hij : i ≠ j) :
    pairLeft p i j = p + p j • (e i - e j) := by
  ext k
  change (if k = i then p i + p j else if k = j then 0 else p k) =
    p k + p j * (e i - e j) k
  rw [sub_single_apply hij]
  split_ifs with hki hkj
  · subst hki; ring
  · subst hkj; ring
  · ring
end BN
