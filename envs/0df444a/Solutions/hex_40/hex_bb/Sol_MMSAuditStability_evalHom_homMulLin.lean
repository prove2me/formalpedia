-- Prove2me | solution 1 for MMSAuditStability.evalHom_homMulLin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:28:16.12102+00:00
-- url     : https://prove2.me/submissions/a0848edb-2f2b-4a5a-bd54-b66be4db3b5c

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_a3.hex_ea.Thm_MMSAuditStability_evalHom_add_eq
import Theorems.hex_62.hex_54.Thm_MMSAuditStability_evalHom_append_zero
import Theorems.hex_26.hex_07.Thm_MMSAuditStability_evalHom_cons_zero
import Theorems.hex_a9.hex_03.Thm_MMSAuditStability_evalHom_scale
import Theorems.hex_27.hex_c2.Thm_MMSAuditStability_length_polyScale

open MMSAuditStability

theorem solution (x y A B : Int) (p : List Int) :
    evalHom x y (homMulLin A B p) = (A * x + B * y) * evalHom x y p := by
  unfold homMulLin
  have h1 : (polyScale B p ++ [0]).length = p.length + 1 := by simp [length_polyScale]
  have h2 : (0 :: polyScale A p).length = p.length + 1 := by simp [length_polyScale]
  rw [evalHom_add_eq x y _ _ (by rw [h1, h2]), evalHom_append_zero, evalHom_cons_zero,
      evalHom_scale, evalHom_scale, Int.add_mul, Int.mul_assoc, Int.mul_assoc,
      Int.mul_left_comm y B, Int.mul_left_comm x A]
  omega
