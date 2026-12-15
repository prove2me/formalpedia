-- Prove2me | solution 1 for Young.Hybrid.sum_primitive_theta_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:40:15.342197+00:00
-- url     : https://prove2.me/submissions/86b564c9-b5a8-402a-bfb1-845844ab131e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Theorems.hex_57.hex_6e.Thm_ElliottHalberstam_eC_add
import Theorems.hex_fb.hex_7f.Thm_ElliottHalberstam_eC_neg
import Theorems.hex_63.hex_a8.Thm_ElliottHalberstam_sum_primitive_le
import Theorems.hex_ad.hex_fc.Thm_Young_Hybrid_parseval_classes
import Theorems.hex_ea.hex_96.Thm_Young_Hybrid_sum_char_normSq_le
import Mathlib

/-!
# The large sieve for the family `χθ`

For integers `Q, k ≥ 1`, the characters `χθ` with `χ` primitive mod `q`, `q ≤ Q`, `(q, k) = 1`,
and `θ` any character mod `k` (not necessarily primitive) satisfy

`∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n < N} a_n χθ(M + n)|²
    ≤ (4N + 5Q²k + 4) ∑_{n < N} |a_n|²`

(`largeSieve_family`). This is the discrete input of Young's hybrid large sieve (the family of
characters in his norm `Δ(Q, k, T, N)`). Note `Q²k`, not `(Qk)²`.

The proof avoids products of primitive characters. Orthogonality over `θ` splits the sum into
residue classes mod `k`; the Gauss sum of `χ` turns each class into additive characters
`e(b n / q)`; Parseval on `ZMod k` turns the classes back into `e(-s n / k)`; and the points
`b/q − s/k` (`(b, q) = 1`, `0 ≤ s < k`) are distinct and `1/(Q²k)`-separated mod `1`
(`family_spaced`), so the additive large sieve (`ElliottHalberstam.largeSieve`) applies.
-/

open Finset ElliottHalberstam

namespace Young.Hybrid

/-! ### The points `b/q − s/k` -/











/-! ### Orthogonality over `θ` and Parseval on `ZMod k` -/

section zmod

variable {k : ℕ} [NeZero k]







end zmod

/-! ### One modulus `q` -/

theorem norm_sum_conj_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : Finset ℕ)
    (a : ℕ → ℂ) (c : ℕ → ZMod q) :
    ‖∑ n ∈ t, (starRingEnd ℂ) (a n) * χ⁻¹ (-(c n))‖ = ‖∑ n ∈ t, a n * χ (c n)‖ := by
  have h1 : ∑ n ∈ t, (starRingEnd ℂ) (a n) * χ⁻¹ (-(c n)) =
      χ⁻¹ (-1) * (starRingEnd ℂ) (∑ n ∈ t, a n * χ (c n)) := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, ← MulChar.star_apply' χ, ← MulChar.star_apply' χ,
      show (-(c n)) = -1 * c n by ring, map_mul, star_mul']
    simp only [RCLike.star_def]
    ring
  have h2 : ‖χ⁻¹ (-1 : ZMod q)‖ = 1 := by
    have : IsUnit (-1 : ZMod q) := isUnit_one.neg
    obtain ⟨u, hu⟩ := this
    rw [← hu]; exact χ⁻¹.unit_norm_eq_one u
  rw [h1, norm_mul, h2, one_mul, RCLike.norm_conj]

theorem norm_sum_conj_eC (t : Finset ℕ) (a : ℕ → ℂ) (y : ℕ → ℝ) :
    ‖∑ n ∈ t, (starRingEnd ℂ) (a n) * eC (-(y n))‖ = ‖∑ n ∈ t, a n * eC (y n)‖ := by
  have : ∑ n ∈ t, (starRingEnd ℂ) (a n) * eC (-(y n)) =
      (starRingEnd ℂ) (∑ n ∈ t, a n * eC (y n)) := by
    rw [map_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, eC_neg]
  rw [this, RCLike.norm_conj]





end Young.Hybrid



open Finset ElliottHalberstam
open Young
open Young.Hybrid

open scoped Classical in
/-- One modulus `q` coprime to `k`:
`q ∑*_χ ∑_θ |∑_n a_n χθ(M+n)|² ≤ (φ(q) φ(k)/k) ∑_{(b,q)=1} ∑_{s<k} |∑_n a_n e((M+n)(b/q − s/k))|²`.
-/
theorem solution {q k : ℕ} [NeZero q] [NeZero k] (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
        ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q) * θ ((M + n : ℤ) : ZMod k)‖ ^ 2 ≤
      q.totient * k.totient / k * ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
        ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  -- the coefficients restricted to the class `j` mod `k`
  set A : ZMod k → ℕ → ℂ := fun j n ↦ if ((M + n : ℤ) : ZMod k) = j then a n else 0 with hA
  -- Step A: orthogonality over `θ`
  have stepA : ∀ χ : DirichletCharacter ℂ q,
      ∑ θ : DirichletCharacter ℂ k,
          ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q) * θ ((M + n : ℤ) : ZMod k)‖ ^ 2 ≤
        k.totient * ∑ j : ZMod k, ‖∑ n ∈ range N, A j n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 := by
    intro χ
    refine le_trans (le_of_eq ?_) (sum_char_normSq_le (range N)
      (fun n ↦ a n * χ ((M + n : ℤ) : ZMod q)) (fun n ↦ ((M + n : ℤ) : ZMod k))) |>.trans
      (le_of_eq ?_)
    · rfl
    · congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      congr 2
      rw [sum_filter]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [hA]; split_ifs <;> simp
  -- Step B: Gauss sums, for each class `j`
  have stepB : ∀ j : ZMod k,
      (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ range N, A j n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 ≤
        q.totient * ∑ b ∈ range q with Nat.Coprime b q,
          ‖∑ n ∈ range N, A j n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 := by
    intro j
    have h := sum_primitive_le M N (fun n ↦ (starRingEnd ℂ) (A j n)) (q := q)
    simp only [norm_sum_conj_inv] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun b _ ↦ ?_
    congr 1
    have := norm_sum_conj_eC (range N) (A j) (fun n ↦ ((M : ℝ) + n) * ((b : ℝ) / q))
    rw [← this]
    congr 1
    refine sum_congr rfl fun n _ ↦ ?_
    congr 2; ring
  -- Step C: Parseval mod `k`, for each `b`
  have stepC : ∀ b : ℕ,
      ∑ j : ZMod k, ‖∑ n ∈ range N, A j n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 =
        (1 / k) * ∑ s ∈ range k,
          ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
    intro b
    have h := parseval_classes (k := k) (range N)
      (fun n ↦ a n * eC (((M : ℝ) + n) * ((b : ℝ) / q))) (fun n ↦ M + n)
    have e1 : ∑ j : ZMod k, ‖∑ n ∈ range N, A j n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 =
        ∑ j : ZMod k, ‖∑ n ∈ (range N).filter (fun n : ℕ ↦ ((M + n : ℤ) : ZMod k) = j),
          a n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 := by
      refine sum_congr rfl fun j _ ↦ ?_
      congr 2
      rw [sum_filter]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [hA]; split_ifs <;> simp
    have e2 : ∑ s ∈ range k, ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q)) *
          eC (((M + n : ℤ) : ℝ) * (-(s : ℝ) / k))‖ ^ 2 =
        ∑ s ∈ range k,
          ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
      refine sum_congr rfl fun s _ ↦ ?_
      congr 2
      refine sum_congr rfl fun n _ ↦ ?_
      rw [mul_assoc, ← eC_add]
      push_cast
      congr 2; ring
    rw [e1, ← e2, ← h, one_div, ← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul]
  calc (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
        ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q) * θ ((M + n : ℤ) : ZMod k)‖ ^ 2
      ≤ (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          k.totient * ∑ j : ZMod k, ‖∑ n ∈ range N, A j n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ ↦ stepA χ) (by positivity)
    _ = k.totient * ∑ j : ZMod k, (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ range N, A j n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 := by
        simp_rw [← mul_sum]; rw [sum_comm]; ring
    _ ≤ k.totient * ∑ j : ZMod k, q.totient * ∑ b ∈ range q with Nat.Coprime b q,
          ‖∑ n ∈ range N, A j n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ stepB j) (by positivity)
    _ = q.totient * k.totient * ∑ b ∈ range q with Nat.Coprime b q, ∑ j : ZMod k,
          ‖∑ n ∈ range N, A j n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 := by
        simp_rw [← mul_sum]; rw [sum_comm]; ring
    _ = _ := by
        simp_rw [stepC, ← mul_sum]; ring
