-- Prove2me | solution 1 for BN.rayleigh_le_lambdaMax
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:57:19.684444+00:00
-- url     : https://prove2.me/submissions/05144bc2-eb6f-4067-97da-33fb48932ea7

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
import Theorems.hex_30.hex_96.Thm_BN_parseval_eigenvectorBasis
import Theorems.hex_bd.hex_aa.Thm_BN_isHermitian_quadratic
import Theorems.hex_54.hex_f0.Thm_BN_eigenvalues_le_lambdaMax

set_option autoImplicit true
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution [Nonempty n] (hB : B.IsHermitian) {u : n → ℝ}
    (hu : u ⬝ᵥ u = 1) :
    u ⬝ᵥ B *ᵥ u ≤ lambdaMax hB := by
  rw [isHermitian_quadratic hB]
  have hle :
      ∑ k, hB.eigenvalues k * ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ u) ^ 2 ≤
        ∑ k, lambdaMax hB * ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ u) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (eigenvalues_le_lambdaMax hB k) (sq_nonneg _)
  refine hle.trans_eq ?_
  rw [← Finset.mul_sum, parseval_eigenvectorBasis, hu, mul_one]
end BN
