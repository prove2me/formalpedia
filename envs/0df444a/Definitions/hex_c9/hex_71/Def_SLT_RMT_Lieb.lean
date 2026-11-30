-- Prove2me | Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
-- name    : SLT_RMT_Lieb
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:26:12.427929+00:00
-- url     : https://prove2.me/theorems/c97186d2-9e89-5139-98af-0fb226288a5d
-- title:
--   Lieb
-- statement:
--   Definitions and structural lemmas for Lieb, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
namespace RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
def matrixEntryLinearMap (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => n → ℝ) i)
variable [Fintype n]
def matrixQuadraticFormLinearMap (x : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  ∑ i, ∑ j, (x i * x j) • matrixEntryLinearMap i j
variable [DecidableEq n]
def lieb_inequality_random_matrices_hdp
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ) : Prop :=
  H.IsHermitian →
    (∀ᵐ ω ∂μ, (Z ω).IsHermitian) →
      Integrable (fun ω => Matrix.trace (exp (H + Z ω))) μ →
        Integrable (fun ω => exp (Z ω)) μ →
          ∫ ω, Matrix.trace (exp (H + Z ω)) ∂μ ≤
            Matrix.trace (exp (H + CFC.log (∫ ω, exp (Z ω) ∂μ)))
end RMT


