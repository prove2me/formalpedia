-- Prove2me | solution 1 for BN.U_weighted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:47:34.029579+00:00
-- url     : https://prove2.me/submissions/ac38532a-f254-49d4-bc20-94223b7159ab

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_46.hex_68.Thm_BN_Vvec_one
import Theorems.hex_4e.hex_fb.Thm_BN_bhat_zero
import Theorems.hex_a9.hex_ee.Thm_BN_bhat_one
import Theorems.hex_8f.hex_5a.Thm_BN_Vvec_zero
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
theorem _root_.solution (γ x : ℝ) (hγ : 0 < γ) :
    a0 t q * U t q γ x 1 + Real.sqrt 2 * m t q 1 * U t q γ x 0 =
      Real.sqrt 2 * P t q x := by
  simp only [U, P, Pi.add_apply, Pi.smul_apply, bhat_zero, bhat_one, Vvec_zero, Vvec_one,
    smul_eq_mul]
  field_simp [hγ.ne']
  ring
end BN
