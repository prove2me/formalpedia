-- Prove2me | solution 1 for PriorAgnosticAgg.table7_profiles
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:36:31.328307+00:00
-- url     : https://prove2.me/submissions/189d4ee7-aa01-46b6-94a1-28ac4a11af17

import Mathlib

namespace PriorAgnosticAgg

/-- Table 7 facts (arXiv:2604.24517v2, proof of Proposition 5.4, p. 24): every signal profile has
probability `1/4`; each expert's report `E[θ | sᵢ]` equals `1/2` whatever the signal; the omniscient
forecast `E[θ | s₁,s₂]` is `0` on concordant and `1` on discordant profiles; consequently any
aggregator (which sees only the constant reports `(1/2,1/2)` and must output a constant `c`) has
squared loss to the omniscient forecast at least `1/4`.
Here `table7Joint θ s₁ s₂` is the joint probability of `(θ,s₁,s₂)` (state `true` ↦ 1, signal `true` ↦ `s_H`):
`1/4` when `θ = 1` exactly on discordant signal pairs, `0` otherwise. -/
theorem table7_profiles (table7Joint : Bool → Bool → Bool → ℝ)
    (hP : table7Joint = fun θ s₁ s₂ => if xor s₁ s₂ = θ then 1 / 4 else 0) :
    (∀ s₁ s₂ : Bool, table7Joint false s₁ s₂ + table7Joint true s₁ s₂ = 1 / 4) ∧
    (∀ s₁ : Bool, (∑ s₂ : Bool, table7Joint true s₁ s₂) / (∑ θ : Bool, ∑ s₂ : Bool, table7Joint θ s₁ s₂)
        = 1 / 2) ∧
    (∀ s₂ : Bool, (∑ s₁ : Bool, table7Joint true s₁ s₂) / (∑ θ : Bool, ∑ s₁ : Bool, table7Joint θ s₁ s₂)
        = 1 / 2) ∧
    (∀ s₁ s₂ : Bool, table7Joint true s₁ s₂ / (table7Joint false s₁ s₂ + table7Joint true s₁ s₂)
        = if xor s₁ s₂ then 1 else 0) ∧
    (∀ c : ℝ, 1 / 4 ≤ ∑ s₁ : Bool, ∑ s₂ : Bool, (table7Joint false s₁ s₂ + table7Joint true s₁ s₂) *
        (c - table7Joint true s₁ s₂ / (table7Joint false s₁ s₂ + table7Joint true s₁ s₂)) ^ 2) := by
  subst hP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s₁ s₂; cases s₁ <;> cases s₂ <;> norm_num
  · intro s₁; cases s₁ <;> norm_num [Fintype.sum_bool]
  · intro s₂; cases s₂ <;> norm_num [Fintype.sum_bool]
  · intro s₁ s₂; cases s₁ <;> cases s₂ <;> norm_num
  · intro c
    simp only [Fintype.sum_bool]; norm_num
    nlinarith [sq_nonneg (c - 1 / 2)]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (table7Joint : Bool → Bool → Bool → ℝ)
    (hP : table7Joint = fun θ s₁ s₂ => if xor s₁ s₂ = θ then 1 / 4 else 0) :
    (∀ s₁ s₂ : Bool, table7Joint false s₁ s₂ + table7Joint true s₁ s₂ = 1 / 4) ∧
    (∀ s₁ : Bool, (∑ s₂ : Bool, table7Joint true s₁ s₂) / (∑ θ : Bool, ∑ s₂ : Bool, table7Joint θ s₁ s₂)
        = 1 / 2) ∧
    (∀ s₂ : Bool, (∑ s₁ : Bool, table7Joint true s₁ s₂) / (∑ θ : Bool, ∑ s₁ : Bool, table7Joint θ s₁ s₂)
        = 1 / 2) ∧
    (∀ s₁ s₂ : Bool, table7Joint true s₁ s₂ / (table7Joint false s₁ s₂ + table7Joint true s₁ s₂)
        = if xor s₁ s₂ then 1 else 0) ∧
    (∀ c : ℝ, 1 / 4 ≤ ∑ s₁ : Bool, ∑ s₂ : Bool, (table7Joint false s₁ s₂ + table7Joint true s₁ s₂) *
        (c - table7Joint true s₁ s₂ / (table7Joint false s₁ s₂ + table7Joint true s₁ s₂)) ^ 2) :=
  table7_profiles table7Joint hP
