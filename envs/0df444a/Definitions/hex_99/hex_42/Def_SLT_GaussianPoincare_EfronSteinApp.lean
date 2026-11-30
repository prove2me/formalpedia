-- Prove2me | Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
-- name    : SLT_GaussianPoincare_EfronSteinApp
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:59:24.896565+00:00
-- url     : https://prove2.me/theorems/99427310-b868-504f-adad-77f99400c358
-- title:
--   Efron Stein App
-- statement:
--   Definitions and structural lemmas for Efron Stein App, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
namespace EfronSteinApp
section SquareIntegrability
variable {Ω : Type*}
def CompactlySupportedSmooth (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ HasCompactSupport f
variable [MeasurableSpace Ω]
end SquareIntegrability
section EfronSteinRademacher
open RademacherApprox
variable {Ω : Type*} {n : ℕ}
def rademacherSumFlipped (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  rademacherSum ε n ω - 2 * ε i ω / Real.sqrt n
def aPlus (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  rademacherSum ε n ω + (1 - ε i ω) / Real.sqrt n
def aMinus (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  rademacherSum ε n ω - (1 + ε i ω) / Real.sqrt n
def ZPlus (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  f ((√n)⁻¹ * (1 + ∑ j ∈ Finset.univ.erase i, ε j ω))
def ZMinus (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  f ((√n)⁻¹ * (-1 + ∑ j ∈ Finset.univ.erase i, ε j ω))
end EfronSteinRademacher
section MainTheorem
open RademacherApprox
variable (n : ℕ)
abbrev RademacherSpace (n : ℕ) := Fin n → ℝ
def rademacherProductMeasure (n : ℕ) : Measure (RademacherSpace n) :=
  Measure.pi (fun _ : Fin n => rademacherMeasure)
instance isProbabilityMeasure_rademacherProduct (n : ℕ) :
    IsProbabilityMeasure (rademacherProductMeasure n) :=
  Measure.pi.instIsProbabilityMeasure _
def rademacherSumProd (x : RademacherSpace n) : ℝ :=
  (√n)⁻¹ * ∑ i : Fin n, x i
def aPlusProd (i : Fin n) (x : RademacherSpace n) : ℝ :=
  rademacherSumProd n x + (1 - x i) / Real.sqrt n
def aMinusProd (i : Fin n) (x : RademacherSpace n) : ℝ :=
  rademacherSumProd n x - (1 + x i) / Real.sqrt n
variable [NeZero n]
end MainTheorem
end EfronSteinApp
end


