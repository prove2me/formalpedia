-- Prove2me | solution 1 for FrozenGapSingleBlock.single_block
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:55:08.346058+00:00
-- url     : https://prove2.me/submissions/68b079b1-65fc-4042-a090-47ad926c655b

import Mathlib

/-!
# One exceptional block among `k`

For a common block map `x ↦ (A x + B) / D`, the chronological word `X^(k-1) Y` has numerator
`N = Σ_{j<k-1} A^(k-1-j) D^j B_X + D^(k-1) B_Y` and defect `D^k - A^k = (D - A) S_k`,
`S_k = Σ_{j<k} A^(k-1-j) D^j`.  Main result (`single_block`): if `A`, `D` are coprime,
`b₁ ≠ b₂` and `|b₂ - b₁| < S_k`, then `D^k - A^k ∤ N`.  Corollary (`single_block_phi3`): for
`k ≥ 3`, `0 ≤ A`, `1 ≤ D`, the bound `|b₂ - b₁| < D^2 + D A + A^2` suffices.

Proof.  `N = S_k b₁ + D^(k-1) (b₂ - b₁)`, so divisibility gives `S_k ∣ D^(k-1) (b₂ - b₁)`; as
`S_k = A^(k-1) + D S_(k-1)` is coprime to `D`, `S_k ∣ b₂ - b₁`, and the size bound forces
`b₂ = b₁`.  For `k = 3` this is the `XXY` test.
-/

namespace FrozenGapSingleBlock

theorem S_succ (A D : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), A ^ (k + 1 - 1 - j) * D ^ j =
      A ^ k + D * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, pow_succ]
    ring

/-- `(D - A) S_k = D^k - A^k`. -/
theorem geom (A D : ℤ) (k : ℕ) :
    (D - A) * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j = D ^ k - A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [S_succ]
    linear_combination D * ih

/-- `S_k` is coprime to `D` (it is `≡ A^(k-1)` modulo `D`). -/
theorem S_coprime (A D : ℤ) (hcop : IsCoprime A D) (n : ℕ) :
    IsCoprime (∑ j ∈ Finset.range (n + 1), A ^ (n + 1 - 1 - j) * D ^ j) D := by
  rw [S_succ]
  obtain ⟨u, v, huv⟩ := hcop.pow_left (m := n)
  exact ⟨u, v - u * ∑ j ∈ Finset.range n, A ^ (n - 1 - j) * D ^ j, by linear_combination huv⟩

/-- The top split `S_k = Σ_{j<k-1} A^(k-1-j) D^j + D^(k-1)`. -/
theorem S_top (A D : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), A ^ (n + 1 - 1 - j) * D ^ j =
      ∑ j ∈ Finset.range n, A ^ (n + 1 - 1 - j) * D ^ j + D ^ n := by
  rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul]

/-- Core form: `D^k - A^k ∤ S_k b₁ + D^(k-1) (b₂ - b₁)`. -/
theorem core (A D b₁ b₂ : ℤ) (n : ℕ) (hcop : IsCoprime A D) (hne : b₁ ≠ b₂)
    (hsize : |b₂ - b₁| < ∑ j ∈ Finset.range (n + 1), A ^ (n + 1 - 1 - j) * D ^ j) :
    ¬ (D ^ (n + 1) - A ^ (n + 1)) ∣
      (∑ j ∈ Finset.range (n + 1), A ^ (n + 1 - 1 - j) * D ^ j) * b₁ + D ^ n * (b₂ - b₁) := by
  intro h
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ Finset.range (n + 1), A ^ (n + 1 - 1 - j) * D ^ j := ⟨_, rfl⟩
  have hgeom := geom A D (n + 1)
  rw [← hS] at hgeom hsize h
  have hcopS := S_coprime A D hcop n
  rw [← hS] at hcopS
  have h1 : S ∣ S * b₁ + D ^ n * (b₂ - b₁) := (Dvd.intro_left (D - A) hgeom).trans h
  have h2 : S ∣ D ^ n * (b₂ - b₁) := (dvd_add_right (dvd_mul_right _ _)).mp h1
  have h3 : S ∣ b₂ - b₁ := (hcopS.pow_right (n := n)).dvd_of_dvd_mul_left h2
  exact hne (by linarith [Int.eq_zero_of_abs_lt_dvd h3 hsize])

/-- **One exceptional block among `k`.** -/
theorem single_block (A D b₁ b₂ : ℤ) (k : ℕ) (hk : 1 ≤ k) (hcop : IsCoprime A D)
    (hne : b₁ ≠ b₂) (hsize : |b₂ - b₁| < ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j) :
    ¬ (D ^ k - A ^ k) ∣
      ∑ j ∈ Finset.range (k - 1), A ^ (k - 1 - j) * D ^ j * b₁ + D ^ (k - 1) * b₂ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have e : ∑ j ∈ Finset.range (n + 1 - 1), A ^ (n + 1 - 1 - j) * D ^ j * b₁ +
      D ^ (n + 1 - 1) * b₂ =
      (∑ j ∈ Finset.range (n + 1), A ^ (n + 1 - 1 - j) * D ^ j) * b₁ + D ^ n * (b₂ - b₁) := by
    rw [S_top, show n + 1 - 1 = n by omega, add_mul, Finset.sum_mul]
    ring
  rw [e]
  exact core A D b₁ b₂ n hcop hne hsize

/-- `Φ₃ ≤ S_k` for `k ≥ 3`, `0 ≤ A`, `1 ≤ D`. -/
theorem phi3_le_S (A D : ℤ) (m : ℕ) (hA : 0 ≤ A) (hD : 1 ≤ D) :
    D ^ 2 + D * A + A ^ 2 ≤ ∑ j ∈ Finset.range (m + 3), A ^ (m + 3 - 1 - j) * D ^ j := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hrest : 0 ≤ ∑ j ∈ Finset.range m, A ^ (m + 3 - 1 - j) * D ^ j :=
    Finset.sum_nonneg (fun j _ => by positivity)
  rw [show m + 3 - 1 - m = 2 by omega, show m + 3 - 1 - (m + 1) = 1 by omega,
    show m + 3 - 1 - (m + 2) = 0 by omega]
  have hDm : 1 ≤ D ^ m := one_le_pow₀ hD
  have hD0 : 0 ≤ D := by linarith
  have h1 : A ^ 2 ≤ A ^ 2 * D ^ m := le_mul_of_one_le_right (by positivity) hDm
  have h2 : D * A ≤ A ^ 1 * D ^ (m + 1) := by
    rw [pow_one, pow_succ]
    nlinarith [mul_nonneg hA hD0]
  have h3 : D ^ 2 ≤ A ^ 0 * D ^ (m + 2) := by
    rw [pow_zero, one_mul, pow_add]
    nlinarith [sq_nonneg D]
  linarith

/-- Corollary with the `XXY`-type bound `|b₂ - b₁| < D^2 + D A + A^2`, for `k ≥ 3`. -/
theorem single_block_phi3 (A D b₁ b₂ : ℤ) (k : ℕ) (hk : 3 ≤ k) (hA : 0 ≤ A) (hD : 1 ≤ D)
    (hcop : IsCoprime A D) (hne : b₁ ≠ b₂) (hsize : |b₂ - b₁| < D ^ 2 + D * A + A ^ 2) :
    ¬ (D ^ k - A ^ k) ∣
      ∑ j ∈ Finset.range (k - 1), A ^ (k - 1 - j) * D ^ j * b₁ + D ^ (k - 1) * b₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact single_block A D b₁ b₂ (m + 3) (by omega) hcop hne
    (lt_of_lt_of_le hsize (phi3_le_S A D m hA hD))

/-- Non-vacuity: `A = 3`, `D = 4`, `k = 4`, `b = (1, 2)` (`S_4 = 175`). -/
example : IsCoprime (3 : ℤ) 4 ∧ (1 : ℤ) ≠ 2 ∧
    |(2 : ℤ) - 1| < ∑ j ∈ Finset.range 4, (3 : ℤ) ^ (4 - 1 - j) * 4 ^ j := by
  refine ⟨⟨-1, 1, by norm_num⟩, by norm_num, ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

end FrozenGapSingleBlock

theorem solution (A D b₁ b₂ : ℤ) (k : ℕ) (hk : 1 ≤ k) (hcop : IsCoprime A D)
    (hne : b₁ ≠ b₂) (hsize : |b₂ - b₁| < ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j) :
    ¬ (D ^ k - A ^ k) ∣
      ∑ j ∈ Finset.range (k - 1), A ^ (k - 1 - j) * D ^ j * b₁ + D ^ (k - 1) * b₂ :=
  FrozenGapSingleBlock.single_block A D b₁ b₂ k hk hcop hne hsize
