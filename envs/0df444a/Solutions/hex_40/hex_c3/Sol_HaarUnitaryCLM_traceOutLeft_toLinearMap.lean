-- Prove2me | solution 1 for HaarUnitaryCLM.traceOutLeft_toLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:41:46.936784+00:00
-- url     : https://prove2.me/submissions/f17c261d-4be2-4535-b51d-6900489f7515

import Mathlib.Algebra.Central.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d4.hex_ed.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction_IntegralJensen
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore

set_option autoImplicit true
open QuantumState QuantumChannel TensorCFC
open MeasureTheory MeasureTheory.Measure
open GeneralizedPerspectiveFunction
open scoped ComplexOrder TensorProduct
open HaarUnitaryCLM
universe u
variable {ℋ₁ : Type u} {ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂]
namespace HaarUnitaryCLM
theorem _root_.solution
    (X : B (ℋ₁ ⊗[ℂ] ℋ₂)) :
    ((traceOutLeft X : B ℋ₂) : L ℋ₂) =
      QuantumChannel.traceOutLeft (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) := rfl
end HaarUnitaryCLM
