-- Prove2me | solution 1 for BN.cauchySchwarz_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:54.599652+00:00
-- url     : https://prove2.me/submissions/ac11e67a-1df7-4d5c-b3eb-558a2ed21c86

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational

set_option autoImplicit true
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (α β a b : ℝ) :
    α * a + β * b ≤
      Real.sqrt (α ^ 2 + β ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := by
  have hcs : (α * a + β * b) ^ 2 ≤ (α ^ 2 + β ^ 2) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (α * b - β * a)]
  have hnn : 0 ≤ α ^ 2 + β ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    α * a + β * b
        ≤ |α * a + β * b| := le_abs_self _
    _ = Real.sqrt ((α * a + β * b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((α ^ 2 + β ^ 2) * (a ^ 2 + b ^ 2)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (α ^ 2 + β ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) :=
      Real.sqrt_mul hnn _
end BN
