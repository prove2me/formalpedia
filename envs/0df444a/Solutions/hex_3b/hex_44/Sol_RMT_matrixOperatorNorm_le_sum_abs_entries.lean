-- Prove2me | solution 1 for RMT.matrixOperatorNorm_le_sum_abs_entries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:22.35916+00:00
-- url     : https://prove2.me/submissions/c888678c-24ad-4b86-bff8-a676039eeb61

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_c4.hex_ee.Thm_RMT_matrixOperatorNorm_le_of_forall_unit_abs_inner_le
import Theorems.hex_f8.hex_33.Thm_RMT_inner_matrix_eq_sum_entries
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixOperatorNorm A ≤ ∑ p : Fin m × Fin n, |A p.1 p.2| := by
  refine matrixOperatorNorm_le_of_forall_unit_abs_inner_le A
    (Finset.sum_nonneg fun p _ => abs_nonneg (A p.1 p.2)) ?_
  intro x y hx hy
  rw [inner_matrix_eq_sum_entries]
  calc
    |∑ p : Fin m × Fin n, (x p.2 * y p.1) * A p.1 p.2|
        ≤ ∑ p : Fin m × Fin n, |(x p.2 * y p.1) * A p.1 p.2| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin m × Fin n, |A p.1 p.2| := by
      apply Finset.sum_le_sum
      intro p _
      have hx_coord : |x p.2| ≤ 1 := by
        have h := PiLp.norm_apply_le (x := x) p.2
        simpa [Real.norm_eq_abs, hx] using h
      have hy_coord : |y p.1| ≤ 1 := by
        have h := PiLp.norm_apply_le (x := y) p.1
        simpa [Real.norm_eq_abs, hy] using h
      have hxy : |x p.2| * |y p.1| ≤ 1 * 1 := by
        exact mul_le_mul hx_coord hy_coord (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      calc
        |(x p.2 * y p.1) * A p.1 p.2|
            = |x p.2| * |y p.1| * |A p.1 p.2| := by
              rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * |A p.1 p.2| := by
              exact mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
        _ = |A p.1 p.2| := by ring
end RMT
