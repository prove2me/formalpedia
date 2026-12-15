-- Prove2me | Definitions.hex_98.hex_21.Def_PrelimSieveBookPubS2
-- name    : PrelimSieveBookPubS2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T13:47:18.463764+00:00
-- url     : https://prove2.me/theorems/9821ef05-c8a9-5e3f-94ec-bbff70e29f00

import Mathlib
import Definitions.hex_3d.hex_61.Def_TG2_Circle
import Definitions.hex_d6.hex_9a.Def_HelfEbookOnly
import Definitions.hex_6a.hex_98.Def_V2T33_TIIDefs2S
import Theorems.hex_38.hex_c2.Thm_Helfgott_sum_log_sq_primes_le_book2
import Theorems.hex_86.hex_7a.Thm_Helfgott_large_sieve_opt_core
import Theorems.hex_fd.hex_72.Thm_Helfgott_large_sieve_weighted_core
open MeasureTheory
open scoped BigOperators Classical
open Real Finset
open TernaryGoldbach (e)

namespace TernaryGoldbach.Prelim

theorem sum_log_sq_primes_le {y : ℝ} (hy : 2e6 ≤ y) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * y * Real.log y :=
  Helfgott.sum_log_sq_primes_le_book2 hy

theorem large_sieve_opt {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * e (α r * n)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  simpa [TernaryGoldbach.e] using
    Helfgott.large_sieve_opt_core s α hδ hδ1 hsep M N a

theorem large_sieve_weighted {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ * ‖∑ n ∈ Ioc M (M + N), a n * e (α r * n)‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  simpa [TernaryGoldbach.e] using
    Helfgott.large_sieve_weighted_core s α δ hδ hsep M N a

end TernaryGoldbach.Prelim


