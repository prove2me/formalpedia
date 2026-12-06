-- Prove2me | Definitions.hex_f5.hex_43.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerBounds
-- name    : RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:39:34.400168+00:00
-- url     : https://prove2.me/theorems/f5436c0a-de1f-5bfc-91de-9bc43dc50453
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_7_PochhammerBounds
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_7_PochhammerBounds` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_7_PochhammerBounds of the rnote repository at 10f18208.

import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Actual uniform parameter bounds needed for cleared
seed holomorphy, rather than an inference from pointwise summability. -/

namespace RNotes.PartII.Chapter06.ClearedSeed637

open RNotes RNotes.Upstream Filter
open scoped BigOperators Topology

theorem finite_and_infinite_pochhammer_uniform_bound637 (Q : ℂ) (hQ : ‖Q‖ < 1)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℂ, ‖a‖ ≤ M →
      (∀ n : ℕ, ‖finiteQPoch a Q n‖ ≤ K) ∧ ‖qPochhammerInfinity a Q‖ ≤ K := by
  let p : ℕ → ℝ := fun n => ∏ j ∈ Finset.range n, (1 + M * ‖Q‖ ^ j)
  have hsum : Summable (fun j : ℕ => ‖M * ‖Q‖ ^ j‖) := by
    simpa only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hM,
      abs_of_nonneg (norm_nonneg Q)]
      using (summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left M
  have hp : Tendsto p atTop (𝓝 (∏' j : ℕ, (1 + M * ‖Q‖ ^ j))) :=
    (multipliable_one_add_of_summable hsum).hasProd.tendsto_prod_nat
  obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto p hp).exists_norm_le
  have hK0 : 0 ≤ K := (norm_nonneg (p 0)).trans (hK _ ⟨0, rfl⟩)
  refine ⟨K, hK0, ?_⟩
  intro a ha
  have hpartial : ∀ n : ℕ, ‖finiteQPoch a Q n‖ ≤ p n := by
    intro n
    induction n with
    | zero => simp [finiteQPoch, p]
    | succ n ih =>
        rw [finiteQPoch_succ, norm_mul]
        change _ ≤ (∏ j ∈ Finset.range (n + 1), (1 + M * ‖Q‖ ^ j))
        rw [Finset.prod_range_succ]
        have hfactor : ‖1 - a * Q ^ n‖ ≤ 1 + M * ‖Q‖ ^ n := by
          calc
            ‖1 - a * Q ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖a * Q ^ n‖ := norm_sub_le _ _
            _ = 1 + ‖a‖ * ‖Q‖ ^ n := by rw [norm_one, norm_mul, norm_pow]
            _ ≤ 1 + M * ‖Q‖ ^ n := add_le_add_right
              (mul_le_mul_of_nonneg_right ha (pow_nonneg (norm_nonneg Q) n)) 1
        apply mul_le_mul ih hfactor (norm_nonneg _)
        exact Finset.prod_nonneg (fun j _ => by positivity)
  have hbound (n : ℕ) : ‖finiteQPoch a Q n‖ ≤ K :=
    (hpartial n).trans ((le_abs_self (p n)).trans (by simpa only [Real.norm_eq_abs] using hK _ ⟨n, rfl⟩))
  refine ⟨hbound, ?_⟩
  exact le_of_tendsto (tendsto_finiteQPoch_atTop a Q hQ).norm (Eventually.of_forall hbound)

theorem euler_prefix_inverse_uniform_bound637 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖(finiteQPoch Q Q n)⁻¹‖ ≤ K := by
  have ht := (tendsto_finiteQPoch_atTop Q Q hQ).inv₀ (eulerPochhammerInfinity_ne_zero Q hQ)
  obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto
    (fun n : ℕ => (finiteQPoch Q Q n)⁻¹) ht).exists_norm_le
  refine ⟨K, (norm_nonneg ((finiteQPoch Q Q 0)⁻¹)).trans (hK _ ⟨0, rfl⟩), ?_⟩
  intro n
  exact hK _ ⟨n, rfl⟩

end RNotes.PartII.Chapter06.ClearedSeed637


