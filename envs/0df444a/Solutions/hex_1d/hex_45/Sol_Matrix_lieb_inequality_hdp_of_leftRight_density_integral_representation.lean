-- Prove2me | solution 1 for Matrix.lieb_inequality_hdp_of_leftRight_density_integral_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:54.529833+00:00
-- url     : https://prove2.me/submissions/0317a259-6740-4fcb-b3dd-093ac592199a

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
import Theorems.hex_82.hex_cc.Thm_Matrix_traceMatrixRelativeEntropy_klein
import Theorems.hex_44.hex_14.Thm_Matrix_traceMatrixRelativeEntropy_jointConvex
import Theorems.hex_95.hex_a0.Thm_Matrix_lieb_inequality_hdp_of_relativeEntropy_jointConvex_and_klein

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
    (H : Matrix n n ℝ) :
    lieb_inequality_hdp H :=
  lieb_inequality_hdp_of_relativeEntropy_jointConvex_and_klein H
    (fun {A₁ A₂ B₁ B₂} hA₁ hA₂ hB₁ hB₂ {a b} ha hb hab =>
      traceMatrixRelativeEntropy_jointConvex
        (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂)
        hA₁ hA₂ hB₁ hB₂ (a := a) (b := b) ha hb hab)
    (fun {A B} hA hB =>
      traceMatrixRelativeEntropy_klein (A := A) (B := B) hA hB)
end Matrix
