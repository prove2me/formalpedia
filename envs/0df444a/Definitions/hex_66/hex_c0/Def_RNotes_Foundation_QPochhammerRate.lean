-- Prove2me | Definitions.hex_66.hex_c0.Def_RNotes_Foundation_QPochhammerRate
-- name    : RNotes_Foundation_QPochhammerRate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:13:36.268878+00:00
-- url     : https://prove2.me/theorems/66c09b68-9dc8-577e-a7de-cdc91dea4160
-- title:
--   Lost Notebook formalization support module Foundation.QPochhammerRate
-- statement:
--   Support module `RNotes.Foundation.QPochhammerRate` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.QPochhammerRate of the rnote repository at 10f18208.

import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Geometric convergence of finite q-Pochhammer products

The established convergence of `(x;q)_n` supplies a uniform norm bound.
Its one-factor recurrence then bounds successive differences by a geometric
sequence. Summing the geometric tail gives the rate of convergence to the
infinite product. No finite or infinite product is divided by, so zero
factors and the base `q=0` are included throughout.
-/

namespace RNotes
open Filter
open scoped Topology

/-- Extracting the next factor identifies the increment of a finite product.
This polynomial identity remains valid after a product has become zero. -/
theorem finiteQPoch_sub_succ (x q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch x q n - Upstream.finiteQPoch x q (n+1) =
      x*q^n*Upstream.finiteQPoch x q n := by
  rw [Upstream.finiteQPoch_succ]
  ring

/-- A uniform bound for finite products controls their distance to the
infinite product by the tail of the geometric bound on consecutive
increments. The constant depends only on the parameter, base, and bound. -/
theorem finiteQPoch_error_bound_of_bounded (x q : ℂ) (B : ℝ)
    (hq : ‖q‖ < 1) (hB : ∀ n : ℕ, ‖Upstream.finiteQPoch x q n‖ ≤ B) (n : ℕ) :
    ‖Upstream.finiteQPoch x q n - qPochhammerInfinity x q‖ ≤
      (‖x‖*B/(1-‖q‖))*‖q‖^n := by
  have hincrement (k : ℕ) :
      dist (Upstream.finiteQPoch x q k) (Upstream.finiteQPoch x q (k+1)) ≤
        (‖x‖*B)*‖q‖^k := by
    rw [dist_eq_norm, finiteQPoch_sub_succ, norm_mul, norm_mul, norm_pow]
    calc
      ‖x‖*‖q‖^k*‖Upstream.finiteQPoch x q k‖ ≤ ‖x‖*‖q‖^k*B :=
        mul_le_mul_of_nonneg_left (hB k)
          (mul_nonneg (norm_nonneg x) (pow_nonneg (norm_nonneg q) k))
      _ = _ := by ring
  calc
    _ ≤ (‖x‖*B)*‖q‖^n/(1-‖q‖) := by
      have hdist := dist_le_of_le_geometric_of_tendsto ‖q‖ (‖x‖*B) hq hincrement
        (tendsto_finiteQPoch_atTop x q hq) n
      rwa [dist_eq_norm] at hdist
    _ = _ := by ring

/-- Finite q-Pochhammer products approach their infinite product at a
geometric rate for every parameter on the open base disk. Boundedness is
obtained from the already proved convergence, without an exponential product
estimate or any nonvanishing premise. -/
theorem exists_finiteQPoch_error_bound (x q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖Upstream.finiteQPoch x q n - qPochhammerInfinity x q‖ ≤ C*‖q‖^n := by
  obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto _
    (tendsto_finiteQPoch_atTop x q hq)).exists_norm_le
  have hbound (n : ℕ) : ‖Upstream.finiteQPoch x q n‖ ≤ B := hB _ ⟨n,rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbound 0)
  refine ⟨‖x‖*B/(1-‖q‖), div_nonneg (mul_nonneg (norm_nonneg x) hB0)
    (sub_nonneg.mpr hq.le), ?_⟩
  exact finiteQPoch_error_bound_of_bounded x q B hq hbound

/-- The errors of the finite products form an absolutely summable family.
This consequence is useful when separating an Abel series into its limiting
coefficient and its summable error sequence. -/
theorem summable_norm_finiteQPoch_sub_infinity (x q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖Upstream.finiteQPoch x q n - qPochhammerInfinity x q‖) := by
  obtain ⟨C,hC,hbound⟩ := exists_finiteQPoch_error_bound x q hq
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)

end RNotes


