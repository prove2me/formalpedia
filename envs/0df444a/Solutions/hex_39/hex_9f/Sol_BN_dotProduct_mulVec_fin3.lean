-- Prove2me | solution 1 for BN.dotProduct_mulVec_fin3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:41:03.655816+00:00
-- url     : https://prove2.me/submissions/f5c69c31-a86c-432a-96ef-1fd87526d8ee

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_8c.hex_fe.Thm_BN_mulVec_fin3
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (M : Matrix (Fin 3) (Fin 3) ℝ) (z w : Fin 3 → ℝ) :
    z ⬝ᵥ M *ᵥ w =
      z 0 * (M 0 0 * w 0 + M 0 1 * w 1 + M 0 2 * w 2) +
      z 1 * (M 1 0 * w 0 + M 1 1 * w 1 + M 1 2 * w 2) +
      z 2 * (M 2 0 * w 0 + M 2 1 * w 1 + M 2 2 * w 2) := by
  simp [dotProduct, mulVec_fin3, Fin.sum_univ_three]
end BN
