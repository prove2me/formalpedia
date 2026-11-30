-- Prove2me | solution 2 for P2M_BN___00_6cb26900b0d2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:18:08.341535+00:00
-- url     : https://prove2.me/submissions/846648f1-88ed-4354-8132-b8abf9169400

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_2c.hex_4a.Thm_BN_m_zero
import Theorems.hex_c1.hex_c9.Thm_P2M_BN___apply_a711fad19abf
attribute [local simp] BN.v_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution : 𝒜 t q 0 0 = a0 t q := by
  rw [𝒜_apply, a0, m_zero]
  simp
end BN
