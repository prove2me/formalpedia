-- Prove2me | solution 1 for ProductObservables.jordan_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:21:07.520622+00:00
-- url     : https://prove2.me/submissions/1804302f-1d63-4400-8c38-2a1529323909

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs
namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem _root_.solution (A B : Matrix n n ℂ) :
    jordanProduct (jordanProduct A B) (jordanProduct A A) =
      jordanProduct A (jordanProduct B (jordanProduct A A)) := by
  unfold jordanProduct
  simp only [smul_add, smul_sub, mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  module
end ProductObservables
