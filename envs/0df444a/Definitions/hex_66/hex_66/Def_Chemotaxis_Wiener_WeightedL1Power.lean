-- Prove2me | Definitions.hex_66.hex_66.Def_Chemotaxis_Wiener_WeightedL1Power
-- name    : Chemotaxis_Wiener_WeightedL1Power
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:56.328876+00:00
-- url     : https://prove2.me/theorems/666635db-8075-58ad-a3a4-4052b297a45f
-- title:
--   Convolution Powers, Heat Multiplication, and Weight Embeddings
-- statement:
--   The convolution unit is the sequence $\delta_0$ supported at zero with value one. For a complex sequence $a$ on $\mathbb Z$, define its convolution powers and, for every real $\tau$, its heat multiplier by
--   $$
--   a^{*0}=\delta_0,\qquad a^{*(k+1)}=a*a^{*k}\quad(k\in\mathbb N),\qquad (S_\tau a)_n=e^{-\tau(n\pi)^2}a_n\quad(n\in\mathbb Z).
--   $$
--   The unit belongs to every $A^r$, and the weighted sum of coefficient moduli is nonnegative for every sequence and every $r\in\mathbb N$. For $s,r\in\mathbb N$ with $s\le r$, the weights and weighted coefficient moduli at order $s$ are bounded above by their counterparts at order $r$. Consequently, $a\in A^r$ implies $a\in A^s$ and $\|a\|_{A^s}\le\|a\|_{A^r}$.
--
--   The definitions specify repeated convolution and the coefficient action of the periodic heat operator. The weight inequalities control passage from a higher weighted order to a lower one.
-- source:
--   Chemotaxis/Wiener/WeightedL1Power.lean, lines 28-131, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_19.hex_60.Def_Chemotaxis_Wiener_WeightedL1Operators
import Mathlib

set_option maxSynthPendingDepth 3

section
open scoped BigOperators
namespace Chemotaxis.Wiener
/-- The multiplicative unit (Kronecker delta at `0`). -/
def wOne : ℤ → ℂ := fun n => if n = 0 then 1 else 0
/-- Iterated convolution `wPow a k = a^{⋆k}` (`a^{⋆0} = wOne`). -/
noncomputable def wPow (a : ℤ → ℂ) : ℕ → (ℤ → ℂ)
  | 0     => wOne
  | (k+1) => wConv a (wPow a k)
/-- `wOne` lies in every weighted ℓ¹ space (it is finitely supported). -/
theorem memW_wOne (r : ℕ) : MemW r wOne := by
  rw [MemW]
  refine summable_of_hasFiniteSupport ?_
  apply Set.Finite.subset (Set.finite_singleton (0 : ℤ))
  intro n hn
  simp only [Function.mem_support, Set.mem_singleton_iff] at *
  by_contra hne
  apply hn
  simp [wOne, hne]
/-- `wNorm r a` is nonnegative (a tsum of nonnegative terms). -/
theorem wNorm_nonneg (r : ℕ) (a : ℤ → ℂ) : 0 ≤ wNorm r a := by
  rw [wNorm]
  exact tsum_nonneg (fun n => weightedNorm_nonneg r a n)
/-- The heat multiplier `h_τ(n) = exp(-(τ)(nπ)²)`, applied as a pointwise multiplier. -/
noncomputable def heatMul (τ : ℝ) (a : ℤ → ℂ) : ℤ → ℂ :=
  wMul (fun n => (Real.exp (-(τ) * ((n : ℝ) * Real.pi) ^ 2) : ℂ)) a
/-- The weight is monotone in `r` (base `1 + |n| ≥ 1`). -/
theorem wWeight_mono {s r : ℕ} (h : s ≤ r) (n : ℤ) : wWeight s n ≤ wWeight r n := by
  unfold wWeight
  refine pow_le_pow_right₀ ?_ h
  exact le_add_of_nonneg_right (abs_nonneg _)
/-- Termwise: the weighted summand is monotone in `r`. -/
 theorem wterm_mono {s r : ℕ} (h : s ≤ r) (a : ℤ → ℂ) (n : ℤ) :
    wWeight s n * ‖a n‖ ≤ wWeight r n * ‖a n‖ :=
  mul_le_mul_of_nonneg_right (wWeight_mono h n) (norm_nonneg _)
/-- **Embedding** `A^r ⊆ A^s`: if `a ∈ A^r` and `s ≤ r` then `a ∈ A^s`. -/
theorem memW_mono {s r : ℕ} (h : s ≤ r) {a : ℤ → ℂ} (ha : MemW r a) : MemW s a := by
  rw [MemW]
  refine Summable.of_nonneg_of_le
    (fun n => weightedNorm_nonneg s a n) (fun n => wterm_mono h a n) ha
/-- **Norm monotonicity** `wNorm s a ≤ wNorm r a` for `s ≤ r`. -/
theorem wNorm_mono_le {s r : ℕ} (h : s ≤ r) {a : ℤ → ℂ} (ha : MemW r a) :
    wNorm s a ≤ wNorm r a := by
  rw [wNorm, wNorm]
  exact Summable.tsum_mono (memW_mono h ha) ha (fun n => wterm_mono h a n)
end Chemotaxis.Wiener
end


