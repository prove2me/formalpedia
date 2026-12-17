-- Prove2me | Definitions.hex_b8.hex_fc.Def_P06MomentLowOrder
-- name    : P06MomentLowOrder
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T02:03:21.064154+00:00
-- url     : https://prove2.me/theorems/b8fc6b25-ac16-5e46-aed5-fec8455df0de
-- title:
--   Low-order bounded density moments under a mass budget
-- statement:
--   Feasible real densities on [-1,1] are pointwise bounded in absolute value by one and interval-integrable. Lower-order moments vanish. A maximizer has exact absolute mass T; competitors may use at most T.
-- source:
--   P06 continuous bounded-moment auxiliary model; no claim about the general IPS problem or research priority.

module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section
noncomputable section
namespace P06LowMoments
open MeasureTheory

def moment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x^k * f x

def mass (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, |f x|

def FeasibleExact (m : ℕ) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) ∧
  mass f = T ∧
  (∀ k < m, moment f k = 0) ∧
  IntervalIntegrable f volume (-1) 1

def FeasibleBudget (m : ℕ) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) ∧
  mass f ≤ T ∧
  (∀ k < m, moment f k = 0) ∧
  IntervalIntegrable f volume (-1) 1

def Sharp (m : ℕ) (T v : ℝ) : Prop :=
  (∃ f, FeasibleExact m T f ∧ moment f m = v) ∧
  ∀ f, FeasibleBudget m T f → |moment f m| ≤ v
end P06LowMoments
end


