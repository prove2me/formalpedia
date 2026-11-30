-- Prove2me | solution 1 for BN.CP.Pair.interpolate_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:26.743254+00:00
-- url     : https://prove2.me/submissions/f2a8a5bd-b623-4c90-8e89-6b5da5584676

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution {p : n → ℝ} {i j : n} {h t : ℝ}
    (ht : t * (p i * p j) = h) :
    (1 - t) • vecMulVec p p +
        t • (vecMulVec p p + (p i * p j) • vecMulVec (e i - e j) (e i - e j)) =
      vecMulVec p p + h • vecMulVec (e i - e j) (e i - e j) := by
  set L := vecMulVec (e i - e j) (e i - e j)
  set P := vecMulVec p p
  calc
    (1 - t) • P + t • (P + (p i * p j) • L)
        = (1 - t) • P + t • P + t • ((p i * p j) • L) := by
          rw [smul_add, add_assoc]
    _ = (1 - t + t) • P + (t * (p i * p j)) • L := by
          rw [← add_smul, smul_smul]
    _ = P + h • L := by
          simp [ht]
end BN
