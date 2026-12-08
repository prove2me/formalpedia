-- Prove2me | solution 3 for CuspForm.qCoeffLinear_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:24.018748+00:00
-- url     : https://prove2.me/submissions/2f6139b9-856f-4131-9bbe-db04357b7208

import Mathlib
import Definitions.hex_db.hex_1d.Def_CuspForm_QCoeffLinear

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
theorem solution (M : ℕ) (k : ℤ) (n : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) k) :
    CuspForm.qCoeffLinear M k n f = ModularFormClass.qCoeff (⇑f) n := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold CuspForm.qCoeffLinear; try unfold ModularFormClass.qCoeff; first | rfl | simp_all | ring | omega | grind | aesop)
