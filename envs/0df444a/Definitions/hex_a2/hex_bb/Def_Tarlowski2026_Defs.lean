-- Prove2me | Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
-- name    : Tarlowski2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:11:49.449906+00:00
-- url     : https://prove2.me/theorems/a2bb0207-2ba2-56d5-ad12-58a373add2a1
-- title:
--   Sum of digits, increments, asymptotic density, and the tail recursion of the measures mu_t
-- statement:
--   digitSum b n is the base b sum of digits s_b(n); delta b t n = s_b(n+t) - s_b(n) as an integer. HasDensity A alpha says |A intersected with {0,...,N-1}|/N tends to alpha. tail1 b x is the tail mu_1([x, infinity)) of mu_1 = sum over j of (b-1)/b^(j+1) times the point mass at 1-(b-1)j (eq. 2.1). IsTailFamily b H says H_t(x) = mu_t([x, infinity)) obeys H_0(x) = 1 if x <= 0 else 0, H_1 = tail1, and the tail recursion (2.3): H_(tb+r)(x) = (b-r)/b H_t(x-r) + r/b H_(t+1)(x+b-r) for 0 <= r < b.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Sections 1 and 2

import Mathlib

/-!
# Definitions for Tarlowski (2026), "Cusick's Sum-of-Digits Inequality Characterizes Base Two"

arXiv:2612.12249. Base `b ≥ 2`, sum of digits `s_b`, increments
`Δ_t(n) = s_b(n+t) - s_b(n)`, and the tails `H_t(x) = μ_t([x, ∞))` of the
sum-of-digits measures, which the paper computes through the recursion (2.1) to (2.3).
-/

set_option autoImplicit false

open Filter Topology

namespace Tarlowski2026

/-- The base `b` sum of digits `s_b(n)`. -/
def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- The increment `Δ^{(b)}_t(n) = s_b(n + t) - s_b(n)`, an integer. -/
def delta (b t n : ℕ) : ℤ := (digitSum b (n + t) : ℤ) - digitSum b n

/-- `A ⊆ ℕ` has asymptotic density `α`: `|A ∩ {0,…,N-1}| / N → α`. -/
noncomputable def HasDensity (A : Set ℕ) (α : ℝ) : Prop :=
  haveI := Classical.decPred (· ∈ A)
  Tendsto (fun N : ℕ => (((Finset.range N).filter (· ∈ A)).card : ℝ) / N) atTop (𝓝 α)

/-- The tail `μ₁([x, ∞))` of the measure (2.1),
`μ₁ = ∑_{j ≥ 0} (b-1)/b^{j+1} δ_{1-(b-1)j}`. -/
noncomputable def tail1 (b : ℕ) (x : ℤ) : ℝ :=
  ∑' j : ℕ, if x ≤ 1 - ((b : ℤ) - 1) * j then ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) else 0

/-- `H : ℕ → ℤ → ℝ` is the family of tails `H_t(x) = μ_t([x,∞))` in base `b`, as determined
by the paper's recursion: `H_0(x) = 1_{x ≤ 0}` (from `μ₀ = δ₀`), `H_1 = μ₁([x,∞))`, and the
tail recursion (2.3) `H_{tb+r}(x) = (b-r)/b · H_t(x-r) + r/b · H_{t+1}(x+b-r)` for `0 ≤ r < b`. -/
def IsTailFamily (b : ℕ) (H : ℕ → ℤ → ℝ) : Prop :=
  (∀ x : ℤ, H 0 x = if x ≤ 0 then 1 else 0) ∧
  (∀ x : ℤ, H 1 x = tail1 b x) ∧
  ∀ t r : ℕ, r < b → ∀ x : ℤ,
    H (t * b + r) x =
      ((b : ℝ) - r) / b * H t (x - r) + (r : ℝ) / b * H (t + 1) (x + b - r)

end Tarlowski2026


