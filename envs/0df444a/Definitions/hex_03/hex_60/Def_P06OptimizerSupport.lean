-- Prove2me | Definitions.hex_03.hex_60.Def_P06OptimizerSupport
-- name    : P06OptimizerSupport
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T01:17:55.689028+00:00
-- url     : https://prove2.me/theorems/0360dcfe-0a85-5d43-aef0-cb828c83d53d
-- title:
--   Normalized bounded-density moment budget
-- statement:
--   Defines interval-integrable real densities on [-1,1] with pointwise bound one, vanishing lower moments, and normalized absolute mass budget 2(1−κ).
-- source:
--   P06-11 continuous moment support-nesting event, 2026-12-12 21:08 UTC, normalized to H=M=1.

module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section
noncomputable section
namespace P06OptimizerSupport
open MeasureTheory

def moment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x^k * f x

def mass (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, |f x|

def Feasible (m : ℕ) (κ : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) ∧
  mass f ≤ 2*(1-κ) ∧
  (∀ k < m, moment f k = 0) ∧
  IntervalIntegrable f volume (-1) 1

def value (m : ℕ) (κ : ℝ) : ℝ := (2:ℝ)^(1-(m:ℤ))*(1-κ^2)

def Sharp (m : ℕ) (κ : ℝ) : Prop :=
  (∃ f, Feasible m κ f ∧ moment f m = value m κ) ∧
  ∀ f, Feasible m κ f → |moment f m| ≤ value m κ
end P06OptimizerSupport
end


