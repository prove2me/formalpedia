-- Prove2me | solution 2 for GlobalTheory.T.blockUnitary_diagonal_le_of_eigenvalue_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:34.771458+00:00
-- url     : https://prove2.me/submissions/5bc340f4-1379-42f5-8a4c-acf060b6f72f

import Mathlib
import Definitions.hex_8a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnitaryDiagonalLeOfEigenvalueBound
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_26.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnitaryDiagonalLeOfEigenvalueBoundStatement
import Theorems.hex_a9.hex_d4.Thm_GlobalTheory_HoweR_re_diag_le_of_eigen_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι M : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] (s : ι → Bool) (F : ι → ι → Module.End ℂ M), ∀ (U : Submodule ℂ M) (R : ℝ), UnitOn s F U → (∀ (x : ℝ) (y : ι → M), y ≠ 0 → (∀ a, y a ∈ U) → (∀ a, s a = false → y a = 0) → (∀ a, s a = true → ∑ b, F a b (y b) = (x : ℂ) • y a) → x ≤ R) → ∀ a, s a = true → ∀ u ∈ U, u ≠ 0 → ∀ m : ℂ, F a a u = m • u → m.re ≤ R := by
  first | exact @GlobalTheory.HoweR.re_diag_le_of_eigen_bound | exact GlobalTheory.HoweR.re_diag_le_of_eigen_bound | (intros; apply GlobalTheory.HoweR.re_diag_le_of_eigen_bound <;> assumption)
end _root_.GlobalTheory.T
