-- Prove2me | Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
-- name    : SLT_GaussianPoincare_RademacherApprox
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:56:41.421206+00:00
-- url     : https://prove2.me/theorems/13cdabef-02df-5f27-a68f-9d558da35bcd
-- title:
--   Rademacher Approx
-- statement:
--   Definitions and structural lemmas for Rademacher Approx, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
namespace RademacherApprox
def rademacherMeasure : Measure ℝ :=
  (1/2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1/2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
instance isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure := by
  constructor
  simp only [rademacherMeasure, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _)]
  simp only [one_div, mul_one]
  exact ENNReal.inv_two_add_inv_two
def rademacherProbMeasure : ProbabilityMeasure ℝ :=
  ⟨rademacherMeasure, inferInstance⟩
variable {Ω : Type*} [MeasurableSpace Ω]
def IsRademacher (P : Measure Ω) (ε : Ω → ℝ) : Prop :=
  P.map ε = rademacherMeasure
variable (Ω : Type*) [MeasurableSpace Ω]
structure IndepRademacherSeq (P : ProbabilityMeasure Ω) where
  /-- The sequence of Rademacher random variables -/
  ε : ℕ → Ω → ℝ
  /-- Each ε_i is measurable -/
  measurable : ∀ i, Measurable (ε i)
  /-- Each ε_i is Rademacher -/
  isRademacher : ∀ i, IsRademacher (↑P) (ε i)
  /-- The ε_i are independent -/
  indep : iIndepFun ε (↑P)
  /-- The ε_i are identically distributed -/
  ident : ∀ i, IdentDistrib (ε i) (ε 0) (↑P) (↑P)
variable {Ω}
def rademacherSum (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (√n)⁻¹ * ∑ i : Fin n, ε i ω
variable {P : ProbabilityMeasure Ω}
end RademacherApprox
end


