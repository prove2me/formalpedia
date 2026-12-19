-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_extremized_pool_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:16:14.136631+00:00
-- url     : https://prove2.me/submissions/9975f789-f725-4902-ae1b-2296c19727b1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_92.hex_a8.Thm_PriorAgnosticAgg_RegGen_antiextremized_pool_vlow
import Theorems.hex_5d.hex_6e.Thm_PriorAgnosticAgg_RegGen_antiextremized_pool_low
import Theorems.hex_0a.hex_c0.Thm_PriorAgnosticAgg_RegGen_antiextremized_pool
import Theorems.hex_54.hex_5e.Thm_PriorAgnosticAgg_RegGen_extremized_pool
import Theorems.hex_c5.hex_b3.Thm_PriorAgnosticAgg_RegGen_extremized_pool_strong
import Theorems.hex_36.hex_65.Thm_PriorAgnosticAgg_RegGen_extremized_pool_classification

universe u

namespace PriorAgnosticAgg

/-- **Exact threshold for extremizing the average.** For every exponent `k ≥ 1/5`, the pool
`t_k(x₁,x₂) = A^k / (A^k + (1-A)^k)` with `A = (x₁+x₂)/2` is general-minimax if and only if
`k ≤ 2`. -/
theorem RegGen_extremized_pool_iff_aux :
    ∀ k : ℝ, 1/5 ≤ k →
      (RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by
  intro k hk
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h2 := RegGen_extremized_pool_classification.{u}.2 k hc
    rw [h] at h2
    exact lt_irrefl _ h2
  · intro hk2
    rcases le_total k (2/5) with h0 | h0
    · exact RegGen_antiextremized_pool_vlow.{u} k hk h0
    rcases le_total k (3/5) with h1 | h1
    · exact RegGen_antiextremized_pool_low.{u} k h0 h1
    rcases le_total k 1 with h2 | h2
    · exact RegGen_antiextremized_pool.{u} k h1 h2
    rcases le_total k (8/5) with h3 | h3
    · exact RegGen_extremized_pool.{u}.1 k h2 h3
    · exact RegGen_extremized_pool_strong.{u} k h3 hk2

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ∀ k : ℝ, 1/5 ≤ k →
      (RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) :=
  RegGen_extremized_pool_iff_aux.{u}
