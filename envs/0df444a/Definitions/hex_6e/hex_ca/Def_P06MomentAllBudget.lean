-- Prove2me | Definitions.hex_6e.hex_ca.Def_P06MomentAllBudget
-- name    : P06MomentAllBudget
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T01:15:22.614347+00:00
-- url     : https://prove2.me/theorems/6eca5996-05ef-58a5-b1cc-a103ace50c03
-- title:
--   Bounded density moment optimization for every normalized budget
-- statement:
--   A real interval-integrable density on [-1,1], bounded in absolute value by one, has vanishing lower moments and absolute mass at most 2(1-kappa).
-- source:
--   P06 continuous-moment auxiliary model; this result does not assert a general CNF or IPS theorem or research priority.

module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section
noncomputable section
namespace P06AllBudget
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
end P06AllBudget
end


