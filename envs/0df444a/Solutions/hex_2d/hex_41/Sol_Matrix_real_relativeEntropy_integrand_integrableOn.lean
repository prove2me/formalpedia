-- Prove2me | solution 1 for Matrix.real_relativeEntropy_integrand_integrableOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:49.45935+00:00
-- url     : https://prove2.me/submissions/972ffdaa-ac88-4a2e-877d-af7fc8635b3b

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_99.hex_38.Thm_Matrix_real_relativeEntropy_integral_representation
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin


attribute [local simp] Matrix.traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply

set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn
      (fun t : ℝ => ((a - b) ^ 2 * t) / ((a + t * b) * (1 + t) ^ 2))
      (Set.Ioi (0 : ℝ)) := by
  by_cases hab : a = b
  · subst a
    simp
  · rw [IntegrableOn]
    refine Integrable.of_integral_ne_zero ?_
    have hrepr := real_relativeEntropy_integral_representation (a := a) (b := b) ha hb
    have hx : 0 < a / b := div_pos ha hb
    have hxne : a / b ≠ 1 := by
      intro h
      have hbne : b ≠ 0 := hb.ne'
      have : a = b := by
        field_simp [hbne] at h
        exact h
      exact hab this
    have hinner_pos : 0 < (a / b) * Real.log (a / b) - (a / b) + 1 := by
      have hlt := Real.self_sub_one_lt_mul_log hx.le hxne
      linarith
    have hrhs_pos : 0 < a * (Real.log a - Real.log b) - (a - b) := by
      have hrewrite :
          a * (Real.log a - Real.log b) - (a - b) =
            b * ((a / b) * Real.log (a / b) - (a / b) + 1) := by
        rw [Real.log_div ha.ne' hb.ne']
        have hbne : b ≠ 0 := hb.ne'
        field_simp [hbne]
        ring
      rw [hrewrite]
      exact mul_pos hb hinner_pos
    exact ne_of_gt (by simpa [hrepr] using hrhs_pos)
end Matrix
