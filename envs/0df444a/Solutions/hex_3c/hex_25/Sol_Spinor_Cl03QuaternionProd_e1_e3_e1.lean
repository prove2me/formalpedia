-- Prove2me | solution 1 for Spinor.Cl03QuaternionProd.e1_e3_e1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T09:26:14.681262+00:00
-- url     : https://prove2.me/submissions/b64cdab7-4bfe-4645-900a-893171f5f8e7

import Definitions.hex_80.hex_38.Def_Spinor_LowDimensional
import Mathlib.Algebra.QuaternionBasis
import Definitions.hex_e6.hex_8e.Def_Spinor_Cl03QuaternionProd

set_option autoImplicit false
open Spinor
open Spinor.Cl03QuaternionProd
noncomputable section
open scoped Quaternion
open CliffordAlgebra
local notation "H" => ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]
namespace Spinor.Cl03QuaternionProd
theorem _root_.solution : e1 * e3 * e1 = e3 := by
  rw [mul_assoc, e3_mul_e1, mul_neg, ← mul_assoc, e1_mul_e1, neg_one_mul, neg_neg]
end Spinor.Cl03QuaternionProd
