-- Prove2me | solution 2 for LowRankUnivariateSOS.dot_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:02:27.120304+00:00
-- url     : https://prove2.me/submissions/3878624f-1a1f-4793-bce5-7dc8edd1b499

import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Definitions.hex_e7.hex_e6.Def_LowRankUnivariateSOS_PolynomialModel
import Definitions.hex_2f.hex_42.Def_LowRankUnivariateSOS_Socp
set_option autoImplicit true
noncomputable section
open LowRankUnivariateSOS
variable {B : DotForm}
theorem solution (a : ℝ) (p q : Poly) :
    B p (a • q) = a * B p q := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
