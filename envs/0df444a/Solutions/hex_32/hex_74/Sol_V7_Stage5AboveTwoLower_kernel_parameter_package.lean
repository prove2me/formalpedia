-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.kernel_parameter_package
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:51.35619+00:00
-- url     : https://prove2.me/submissions/6f00d644-d7b9-4447-b5ff-fc1d7379c0df

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Theorems.hex_b0.hex_0e.Thm_V7_Stage5AboveTwoLower_one_lt_kernelTheta
import Theorems.hex_75.hex_04.Thm_V7_Stage5AboveTwoLower_two_mul_kernelTheta_lt_kernelR0

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {p : ℝ} {d : ℕ} (hp : 2 < p) (hd : 2 ≤ d) :
    kernelR0 p d = min p (3 * Real.log d) ∧
      1 < kernelTheta p d ∧
      2 * kernelTheta p d < kernelR0 p d := by
  exact ⟨rfl, one_lt_kernelTheta hp hd, two_mul_kernelTheta_lt_kernelR0 hp hd⟩
end V7.Stage5AboveTwoLower
