-- Prove2me | solution 1 for SmithLCM.det_zetaR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:35.921815+00:00
-- url     : https://prove2.me/submissions/082f3f85-0703-48a5-9306-cf9a57ecec5c

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
import Theorems.hex_55.hex_5a.Thm_SmithLCM_zetaR_blockTriangular

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N : ℕ) : (zetaR (R := R) N).det = 1 := by
  rw [Matrix.det_of_upperTriangular (zetaR_blockTriangular N)]
  simp [zetaR]
end SmithLCM
