-- Prove2me | solution 1 for Young.Hybrid.pointwise_trivial
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:44:32.07317+00:00
-- url     : https://prove2.me/submissions/7685d2df-967d-4b89-ba46-4baa2bdfdcad

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_27.hex_57.Thm_Young_Hybrid_norm_add_sq_le_prime
import Theorems.hex_c5.hex_2d.Thm_Young_Hybrid_norm_eit
import Theorems.hex_b8.hex_9a.Thm_Young_Hybrid_norm_sum_sq_le_weighted
import Theorems.hex_5b.hex_94.Thm_Young_Hybrid_pairsHi_bounds
import Theorems.hex_89.hex_80.Thm_Young_Hybrid_sum_pairs_eq_sum_sum
import Theorems.hex_0b.hex_31.Thm_Young_Hybrid_sum_pairs_eq_sum_sum_prime
import Mathlib

/-!
# Young's trivial bound (1.5)

`Δ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)` (`trivial_bound`).

Split the pairs `(a, b)` according to `b ≤ √N` or `b > √N` (then `a < √N`). In the first part,
`∑_{a,b} α_{a,b} λ(a, b) = ∑_{b ≤ √N} \bar{ψ(b)} b^{−it} ∑_{a ≤ N/b} α_{a,b} ψ(a) a^{it}`; Cauchy–Schwarz
with weights `1/b`, `b` and the hybrid large sieve (`hybridLargeSieve`) for each inner sum, of
length `N/b`, give `(∑_{b ≤ √N} 1/b) ∑_b b (Q²kT + N/b) ∑_a |α_{a,b}|²`. The second part is the same
with `a` and `b` exchanged (and `α` conjugated).
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {Q k : ℕ}













/-! ### The pointwise split -/





theorem lam_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t : ℝ)
    (a b : ℕ) :
    lam χ θ t (a, b) = (χ a * θ a * eit t a) * (starRingEnd ℂ) (χ b * θ b * eit t b) := by
  unfold lam eit
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  have : Complex.exp ((t * (Real.log a - Real.log b) : ℝ) * Complex.I) =
      Complex.exp ((t * Real.log a : ℝ) * Complex.I) *
        Complex.exp ((t * Real.log b : ℝ) * -Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

theorem norm_char_mul_le {q : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k)
    (t : ℝ) (n : ℕ) : ‖χ n * θ n * eit t n‖ ≤ 1 := by
  rw [norm_mul, norm_mul, norm_eit, mul_one]
  exact (mul_le_mul (DirichletCharacter.norm_le_one χ _) (DirichletCharacter.norm_le_one θ _)
    (norm_nonneg _) zero_le_one).trans (by norm_num)







theorem pairsLo_bounds {N : ℝ} : ∀ p ∈ pairsLo N,
    (1 ≤ p.1 ∧ p.1 ≤ ⌊N / p.2⌋₊) ∧ (1 ≤ p.2 ∧ p.2 ≤ ⌊Real.sqrt N⌋₊) := by
  intro p hp
  unfold pairsLo at hp
  rw [mem_filter] at hp
  obtain ⟨h1, h2, h3⟩ := mem_pairs hp.1
  have hb : (0 : ℝ) < p.2 := by exact_mod_cast h2
  refine ⟨⟨h1, Nat.le_floor ?_⟩, ⟨h2, Nat.le_floor ?_⟩⟩
  · rw [le_div_iff₀ hb]; exact h3
  · exact Real.le_sqrt_of_sq_le hp.2





/-! ### The trivial bound -/













end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

open scoped Classical in
/-- Pointwise: `|∑_{(a,b)} α_{a,b} λ(a,b)|² ≤ 2H ∑_{b ≤ B} b |∑_{a ≤ N/b} β_b(a) ψ(a) a^{it}|²
+ 2H ∑_{a ≤ B} a |∑_{b ≤ N/a} γ_a(b) ψ(b) b^{it}|²`, `B = ⌊√N⌋`, `H = ∑_{b ≤ B} 1/b`. -/
theorem solution {q : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k)
    (t N : ℝ) (α : ℕ × ℕ → ℂ) :
    ‖∑ p ∈ pairs N, α p * lam χ θ t p‖ ^ 2 ≤
      2 * (∑ b ∈ Icc 1 ⌊Real.sqrt N⌋₊, (1 / (b : ℝ))) * ∑ b ∈ Icc 1 ⌊Real.sqrt N⌋₊, (b : ℝ) *
          ‖∑ a ∈ Icc 1 ⌊N / b⌋₊, (if (a, b) ∈ pairsLo N then α (a, b) else 0) *
            χ a * θ a * eit t a‖ ^ 2 +
        2 * (∑ b ∈ Icc 1 ⌊Real.sqrt N⌋₊, (1 / (b : ℝ))) * ∑ a ∈ Icc 1 ⌊Real.sqrt N⌋₊, (a : ℝ) *
          ‖∑ b ∈ Icc 1 ⌊N / a⌋₊,
            (if (a, b) ∈ pairsHi N then (starRingEnd ℂ) (α (a, b)) else 0) *
              χ b * θ b * eit t b‖ ^ 2 := by
  set B := ⌊Real.sqrt N⌋₊
  have hsplit : ∑ p ∈ pairs N, α p * lam χ θ t p =
      ∑ p ∈ pairsLo N, α p * lam χ θ t p + ∑ p ∈ pairsHi N, α p * lam χ θ t p := by
    unfold pairsLo pairsHi; rw [sum_filter_add_sum_filter_not]
  have hlo : ∑ p ∈ pairsLo N, α p * lam χ θ t p =
      ∑ b ∈ Icc 1 B, (starRingEnd ℂ) (χ b * θ b * eit t b) *
        ∑ a ∈ Icc 1 ⌊N / b⌋₊, (if (a, b) ∈ pairsLo N then α (a, b) else 0) *
          χ a * θ a * eit t a := by
    rw [sum_pairs_eq_sum_sum _ B (fun b ↦ ⌊N / b⌋₊) pairsLo_bounds]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [lam_eq]
    split_ifs <;> ring
  have hhi : ∑ p ∈ pairsHi N, α p * lam χ θ t p =
      ∑ a ∈ Icc 1 B, (χ a * θ a * eit t a) *
        (starRingEnd ℂ) (∑ b ∈ Icc 1 ⌊N / a⌋₊,
          (if (a, b) ∈ pairsHi N then (starRingEnd ℂ) (α (a, b)) else 0) * χ b * θ b * eit t b) := by
    rw [sum_pairs_eq_sum_sum_prime _ B (fun a ↦ ⌊N / a⌋₊) pairsHi_bounds]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [lam_eq]
    split_ifs <;> simp only [map_mul, map_zero, Complex.conj_conj] <;> ring
  rw [hsplit]
  refine (norm_add_sq_le_prime _ _).trans ?_
  have h1 := norm_sum_sq_le_weighted B (fun b ↦ (starRingEnd ℂ) (χ b * θ b * eit t b))
    (fun b ↦ ∑ a ∈ Icc 1 ⌊N / b⌋₊, (if (a, b) ∈ pairsLo N then α (a, b) else 0) *
      χ a * θ a * eit t a) (fun b ↦ by rw [RCLike.norm_conj]; exact norm_char_mul_le χ θ t b)
  have h2 := norm_sum_sq_le_weighted B (fun a ↦ χ a * θ a * eit t a)
    (fun a ↦ (starRingEnd ℂ) (∑ b ∈ Icc 1 ⌊N / a⌋₊,
      (if (a, b) ∈ pairsHi N then (starRingEnd ℂ) (α (a, b)) else 0) * χ b * θ b * eit t b))
    (fun a ↦ norm_char_mul_le χ θ t a)
  simp only [RCLike.norm_conj] at h2
  rw [hlo, hhi]
  nlinarith [h1, h2]
