-- Prove2me | solution 1 for Matrix.trace_exp_monotone_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:19.127997+00:00
-- url     : https://prove2.me/submissions/dedf1f78-4de5-431e-8450-b21510d20e57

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
import Theorems.hex_08.hex_89.Thm_Matrix_trace_cfc_eq_spectralTrace
import Theorems.hex_9a.hex_3d.Thm_Matrix_loewner_trace_functionalCalculus_monotonicity_hdp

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
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : X ≤ Y) :
    trace (exp X) ≤ trace (exp Y) := by
  rw [← CFC.real_exp_eq_normedSpace_exp (a := X) (ha := (show IsSelfAdjoint X from hX)),
    ← CFC.real_exp_eq_normedSpace_exp (a := Y) (ha := (show IsSelfAdjoint Y from hY))]
  rw [trace_cfc_eq_spectralTrace hX Real.exp, trace_cfc_eq_spectralTrace hY Real.exp]
  exact loewner_trace_functionalCalculus_monotonicity_hdp hX hY hXY Real.exp_monotone
end Matrix
