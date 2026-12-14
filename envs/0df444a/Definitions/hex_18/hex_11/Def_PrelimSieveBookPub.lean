-- Prove2me | Definitions.hex_18.hex_11.Def_PrelimSieveBookPub
-- name    : PrelimSieveBookPub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T02:10:46.573773+00:00
-- url     : https://prove2.me/theorems/18114f37-b2be-525e-8143-42ac2dc5aa0e
-- title:
--   PrelimSieveBook (public mirror)
-- statement:
--   Public mirror of axiom-free definition pack PrelimSieveBook for verify import.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_3d.hex_61.Def_TG2_Circle
import Theorems.hex_52.hex_e5.Thm_Helfgott_sum_log_sq_primes_le_book
import Theorems.hex_89.hex_40.Thm_Helfgott_large_sieve_opt2_book
import Theorems.hex_e0.hex_08.Thm_Helfgott_large_sieve_weighted_book
open MeasureTheory
open scoped BigOperators Classical
open Real Finset
open TernaryGoldbach (e)

namespace TernaryGoldbach.Prelim


/-- `∑_{p ≤ y} (log p)^2 ≤ y log y / 2` for primes in `(y/2, y]`. -/
theorem sum_log_sq_primes_le {y : ℝ} (hy : 2e6 ≤ y) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * y * Real.log y :=
  Helfgott.sum_log_sq_primes_le_book hy



/-- Large sieve (optimal). -/
theorem large_sieve_opt {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * e (α r * n)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  simpa [TernaryGoldbach.e, Helfgott.ebook] using
    Helfgott.large_sieve_opt2_book s α hδ hδ1 hsep M N a


/-- Large sieve (weighted). -/
theorem large_sieve_weighted {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ * ‖∑ n ∈ Ioc M (M + N), a n * e (α r * n)‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  simpa [TernaryGoldbach.e, Helfgott.ebook] using
    Helfgott.large_sieve_weighted_book s α δ hδ hsep M N a


end TernaryGoldbach.Prelim


