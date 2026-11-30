-- Prove2me | solution 1 for FrozenGapSingleBlockCollatz.single_block_no_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:55:10.430065+00:00
-- url     : https://prove2.me/submissions/87e07634-8d3b-48d0-afa9-c8ad7d49db5b

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# One exceptional native block among `k`

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), let `X ≠ Y` be words with
the same letter counts, so both act as `x ↦ (A x + B) / D` with `A = 3^p`, `D = 2^K`.  Main result
(`single_block_no_fixed_point`): for `k ≥ 3` the word `X^(k-1) Y` has no integer fixed point, at
every block length and without assuming `A < D`.

Proof.  The word has numerator `A B_X S_(k-1) + D^(k-1) B_Y = S_k B_X + D^(k-1) (B_Y - B_X)` and
defect `D^k - A^k`.  The intercepts are distinct (first differing letter) and satisfy
`0 ≤ B < D^2 ≤ D^2 + D A + A^2 ≤ S_k`, so the pure test `FrozenGapSingleBlock.core` (proved here
in full) applies.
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

end FrozenGapSingleBlock

namespace FrozenGapSingleBlockCollatz

open BalancedFrozenGap

/-! ## Integer data of the composite -/

/-- Slope numerator of a letter. -/
def slope (b : Bool) : ℤ := if b then 59049 else 2187

/-- Intercept numerator of a letter. -/
def icpt (b : Bool) : ℤ := if b then 5103 else 189

/-- Denominator of a letter. -/
def denom (b : Bool) : ℤ := if b then 65536 else 2048

/-- Slope numerator `A` of the composite of a word. -/
def cA : List Bool → ℤ
  | [] => 1
  | b :: w => cA w * slope b

/-- Denominator `D` of the composite of a word. -/
def cD : List Bool → ℤ
  | [] => 1
  | b :: w => cD w * denom b

/-- Intercept numerator `B` of the composite of a word. -/
def cB : List Bool → ℤ
  | [] => 0
  | b :: w => cA w * icpt b + cB w * denom b

/-- Exponent of `3` in `A`. -/
def pe : List Bool → ℕ
  | [] => 0
  | b :: w => pe w + if b then 10 else 7

/-- Exponent of `2` in `D`. -/
def ke : List Bool → ℕ
  | [] => 0
  | b :: w => ke w + if b then 16 else 11

theorem cA_eq (w : List Bool) : cA w = 3 ^ pe w := by
  induction w with
  | nil => simp [cA, pe]
  | cons b w ih => cases b <;> simp [cA, pe, ih, slope, pow_add]

theorem cD_eq (w : List Bool) : cD w = 2 ^ ke w := by
  induction w with
  | nil => simp [cD, ke]
  | cons b w ih => cases b <;> simp [cD, ke, ih, denom, pow_add]

theorem pe_eq_count (w : List Bool) : pe w = 7 * w.count false + 10 * w.count true := by
  induction w with
  | nil => simp [pe]
  | cons b w ih => cases b <;> simp [pe, ih] <;> omega

theorem ke_eq_count (w : List Bool) : ke w = 11 * w.count false + 16 * w.count true := by
  induction w with
  | nil => simp [ke]
  | cons b w ih => cases b <;> simp [ke, ih] <;> omega

theorem cD_pos (w : List Bool) : 0 < cD w := by
  rw [cD_eq]; positivity

/-- The composite map of a word is `x ↦ (A x + B) / D`. -/
theorem wordMap_eq (w : List Bool) (x : ℚ) :
    wordMap w x = ((cA w : ℚ) * x + cB w) / cD w := by
  induction w generalizing x with
  | nil => simp [wordMap, cA, cB, cD]
  | cons b w ih =>
    have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
    cases b <;>
    · simp only [wordMap, ih, letterMap, cA, cB, cD, slope, icpt, denom]
      push_cast
      field_simp
      ring


/-- The closing condition `D - A ∣ B`. -/
def Closes (w : List Bool) : Prop := cD w - cA w ∣ cB w

/-- An integer fixed point of the composite is the same as `D - A ∣ B`. -/
theorem exists_int_fixed_iff (w : List Bool) :
    (∃ x : ℤ, wordMap w (x : ℚ) = x) ↔ Closes w := by
  have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
  constructor
  · rintro ⟨x, hx⟩
    rw [wordMap_eq, div_eq_iff hD] at hx
    have hx' : cA w * x + cB w = x * cD w := by exact_mod_cast hx
    exact ⟨x, by linear_combination hx'⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [wordMap_eq, div_eq_iff hD]
    have : cA w * x + cB w = x * cD w := by rw [hx]; ring
    exact_mod_cast this

/-! ## Algebra of composites -/

theorem cA_append (u v : List Bool) : cA (u ++ v) = cA u * cA v := by
  induction u with
  | nil => simp [cA]
  | cons b u ih => simp only [List.cons_append, cA, ih]; ring

theorem cD_append (u v : List Bool) : cD (u ++ v) = cD u * cD v := by
  induction u with
  | nil => simp [cD]
  | cons b u ih => simp only [List.cons_append, cD, ih]; ring

theorem cB_append (u v : List Bool) : cB (u ++ v) = cA v * cB u + cD u * cB v := by
  induction u with
  | nil => simp [cB, cD]
  | cons b u ih => simp only [List.cons_append, cB, cA_append, cD, ih]; ring

theorem pe_ge {w : List Bool} (hw : w ≠ []) : 7 ≤ pe w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> simp [pe]

theorem ke_ge {w : List Bool} (hw : w ≠ []) : 11 ≤ ke w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> simp [ke]

theorem isCoprime_add_mul {x y : ℤ} (h : IsCoprime x y) (z : ℤ) : IsCoprime (x + y * z) y := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, v - u * z, by linear_combination huv⟩

/-- The defect `D - A` of a nonempty word is coprime to every power of `2` and of `3`. -/
theorem delta_coprime {w : List Bool} (hw : w ≠ []) (m : ℕ) :
    IsCoprime (cD w - cA w) (2 ^ m) ∧ IsCoprime (cD w - cA w) (3 ^ m) := by
  rw [cA_eq, cD_eq]
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  obtain ⟨K, hK⟩ : ∃ K, ke w = K + 1 := ⟨ke w - 1, by have := ke_ge hw; omega⟩
  obtain ⟨p, hp⟩ : ∃ p, pe w = p + 1 := ⟨pe w - 1, by have := pe_ge hw; omega⟩
  rw [hK, hp]
  constructor
  · have h1 : IsCoprime (-(3 : ℤ) ^ (p + 1)) 2 := (h23.symm.pow_left).neg_left
    have h2 := isCoprime_add_mul h1 (2 ^ K)
    have e : (2 : ℤ) ^ (K + 1) - 3 ^ (p + 1) = -(3 : ℤ) ^ (p + 1) + 2 * 2 ^ K := by ring
    rw [e]
    exact h2.pow_right
  · have h1 : IsCoprime ((2 : ℤ) ^ (K + 1)) 3 := h23.pow_left
    have h2 := isCoprime_add_mul h1 (-(3 ^ p))
    have e : (2 : ℤ) ^ (K + 1) - 3 ^ (p + 1) = 2 ^ (K + 1) + 3 * -(3 ^ p) := by ring
    rw [e]
    exact h2.pow_right


/-! ## Residues of native intercepts -/

theorem cA_cons_false (w : List Bool) : cA (false :: w) = cA w * 2187 := rfl
theorem cA_cons_true (w : List Bool) : cA (true :: w) = cA w * 59049 := rfl
theorem cD_cons_false (w : List Bool) : cD (false :: w) = cD w * 2048 := rfl
theorem cD_cons_true (w : List Bool) : cD (true :: w) = cD w * 65536 := rfl
theorem cB_cons_false (w : List Bool) : cB (false :: w) = cA w * 189 + cB w * 2048 := rfl
theorem cB_cons_true (w : List Bool) : cB (true :: w) = cA w * 5103 + cB w * 65536 := rfl

theorem cA_counts {x y : List Bool} (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) : cA x = cA y := by
  rw [cA_eq, cA_eq, pe_eq_count, pe_eq_count, h1, h2]

theorem cD_counts {x y : List Bool} (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) : cD x = cD y := by
  rw [cD_eq, cD_eq, ke_eq_count, ke_eq_count, h1, h2]

theorem eq_nil_of_counts (x : List Bool) (h1 : x.count false = 0) (h2 : x.count true = 0) :
    x = [] := by
  cases x with
  | nil => rfl
  | cons b x =>
    cases b
    · simp at h1
    · simp at h2

theorem cA_odd (w : List Bool) : cA w % 2 = 1 := by
  rw [cA_eq]
  obtain ⟨t, ht⟩ : Odd ((3 : ℤ) ^ pe w) := Odd.pow ⟨1, by norm_num⟩
  omega

theorem cB_odd (w : List Bool) (hw : w ≠ []) : cB w % 2 = 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w =>
    have h := cA_odd w
    cases b
    · rw [cB_cons_false]; omega
    · rw [cB_cons_true]; omega

theorem cB_nonneg (w : List Bool) : 0 ≤ cB w := by
  induction w with
  | nil => simp [cB]
  | cons b w ih =>
    have hA : 0 ≤ cA w := by rw [cA_eq]; positivity
    cases b
    · rw [cB_cons_false]; omega
    · rw [cB_cons_true]; omega

theorem dvd189 (w : List Bool) : 189 ∣ cB w := by
  induction w with
  | nil => simp [cB]
  | cons b w ih =>
    cases b
    · rw [cB_cons_false]; omega
    · rw [cB_cons_true]; omega

theorem dvd5 (w : List Bool) : 5 ∣ cB w - 4 * (cD w - cA w) := by
  induction w with
  | nil => simp [cB, cD, cA]
  | cons b w ih =>
    cases b
    · rw [cB_cons_false, cD_cons_false, cA_cons_false]; omega
    · rw [cB_cons_true, cD_cons_true, cA_cons_true]; omega

theorem dvd2048 (b : Bool) (w : List Bool) : 2048 ∣ 81 * cB (b :: w) - 7 * cA (b :: w) := by
  cases b
  · rw [cB_cons_false, cA_cons_false]; omega
  · rw [cB_cons_true, cA_cons_true]; omega

theorem combine (X Y A D : ℤ) (h1 : 189 ∣ X) (h2 : 189 ∣ Y) (h3 : 5 ∣ X - 4 * (D - A))
    (h4 : 5 ∣ Y - 4 * (D - A)) (h5 : 2048 ∣ 81 * X - 7 * A) (h6 : 2048 ∣ 81 * Y - 7 * A) :
    1935360 ∣ X - Y := by
  have d1 : (189 : ℤ) ∣ X - Y := dvd_sub h1 h2
  have d2 : (5 : ℤ) ∣ X - Y := by
    have h := dvd_sub h3 h4
    rwa [show X - 4 * (D - A) - (Y - 4 * (D - A)) = X - Y by ring] at h
  have d3 : (2048 : ℤ) ∣ X - Y := by
    have h := dvd_sub h5 h6
    rw [show 81 * X - 7 * A - (81 * Y - 7 * A) = 81 * (X - Y) by ring] at h
    exact (show IsCoprime (2048 : ℤ) 81 from ⟨-7, 177, by norm_num⟩).dvd_of_dvd_mul_left h
  have d12 : (189 * 5 : ℤ) ∣ X - Y := IsCoprime.mul_dvd ⟨-1, 38, by norm_num⟩ d1 d2
  have e : (1935360 : ℤ) = 189 * 5 * 2048 := by norm_num
  rw [e]
  exact IsCoprime.mul_dvd ⟨1361, -628, by norm_num⟩ d12 d3

/-- Equal-count native intercepts are congruent modulo `C = 35 · 2^11 · 3^3 = 1935360`. -/
theorem dvdC (x y : List Bool) (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) : 1935360 ∣ cB x - cB y := by
  have hA := cA_counts h1 h2
  have hD := cD_counts h1 h2
  have a1 := dvd189 x
  have a2 := dvd189 y
  have b1 := dvd5 x
  have b2 := dvd5 y
  rcases x with _ | ⟨b, x'⟩
  · rw [eq_nil_of_counts y (by simpa using h1.symm) (by simpa using h2.symm)]
    simp
  · rcases y with _ | ⟨b', y'⟩
    · exact absurd (eq_nil_of_counts _ (by simpa using h1) (by simpa using h2)) (by simp)
    · have c1 := dvd2048 b x'
      have c2 := dvd2048 b' y'
      exact combine _ _ (cA (b' :: y')) (cD (b' :: y')) a1 a2 (by rw [← hA, ← hD]; exact b1) b2
        (by rw [← hA]; exact c1) c2

theorem mixed_ne (x y : List Bool) (h1 : x.count false + 1 = y.count false)
    (h2 : x.count true = y.count true + 1) : cB (false :: x) ≠ cB (true :: y) := by
  have hA : cA (false :: x) = cA (true :: y) := cA_counts (by simp; omega) (by simp; omega)
  rw [cA_cons_false, cA_cons_true] at hA
  have hx : x ≠ [] := by
    rintro rfl
    simp at h2
  have ho := cB_odd x hx
  rw [cB_cons_false, cB_cons_true]
  omega

/-- Distinct words with the same letter counts have distinct intercepts. -/
theorem cB_inj (x : List Bool) : ∀ y : List Bool, x.count false = y.count false →
    x.count true = y.count true → x ≠ y → cB x ≠ cB y := by
  induction x with
  | nil =>
    intro y h1 h2 hne
    exact absurd (eq_nil_of_counts y (by simpa using h1.symm) (by simpa using h2.symm)).symm hne
  | cons b x ih =>
    intro y h1 h2 hne
    cases y with
    | nil =>
      exact absurd (eq_nil_of_counts _ (by simpa using h1) (by simpa using h2)) (by simp)
    | cons b' y =>
      cases b <;> cases b'
      · simp at h1 h2
        have hA := cA_counts h1 h2
        have hne' : x ≠ y := fun h => hne (by rw [h])
        have := ih y h1 h2 hne'
        rw [cB_cons_false, cB_cons_false]
        omega
      · simp at h1 h2
        exact mixed_ne x y (by omega) (by omega)
      · simp at h1 h2
        exact (mixed_ne y x (by omega) (by omega)).symm
      · simp at h1 h2
        have hA := cA_counts h1 h2
        have hne' : x ≠ y := fun h => hne (by rw [h])
        have := ih y h1 h2 hne'
        rw [cB_cons_true, cB_cons_true]
        omega

/-! ## The extreme-spread estimate -/

/-- Forward tracking: with `φ = F_w(0) + 189/139` (distance above the fixed point of `F₁`),
`φ ≤ (2187/2048)^U · L`, `L = 189/139 + 5103/6487 = 1935360/901693`, cleared of denominators. -/
theorem cB_upper (w : List Bool) :
    901693 * cB w + 1226043 * cD w ≤
        1935360 * (2187 : ℤ) ^ w.count false * 65536 ^ w.count true ∧
      cD w ≤ (2187 : ℤ) ^ w.count false * 65536 ^ w.count true := by
  induction w using List.reverseRecOn with
  | nil => norm_num [cB, cD]
  | append_singleton w b ih =>
    obtain ⟨h1, h2⟩ := ih
    have hP : 0 ≤ (2187 : ℤ) ^ w.count false * 65536 ^ w.count true := by positivity
    rw [cB_append, cD_append, List.count_append, List.count_append]
    cases b
    · have e1 : [false].count false = 1 := by simp
      have e2 : [false].count true = 0 := by simp
      have e3 : cA [false] = 2187 := rfl
      have e4 : cB [false] = 189 := rfl
      have e5 : cD [false] = 2048 := rfl
      rw [e1, e2, e3, e4, e5, add_zero, pow_succ]
      constructor <;> nlinarith
    · have e1 : [true].count false = 0 := by simp
      have e2 : [true].count true = 1 := by simp
      have e3 : cA [true] = 59049 := rfl
      have e4 : cB [true] = 5103 := rfl
      have e5 : cD [true] = 65536 := rfl
      rw [e1, e2, e3, e4, e5, add_zero, pow_succ]
      constructor <;> nlinarith

/-! ## All-length bound `0 ≤ B < D^2` -/

/-- `a^U k ≤ b^U` for `U ≥ 1`, `1 ≤ k`, `0 ≤ a`, `a k ≤ b`. -/
theorem pow_gap (a b k : ℤ) (U : ℕ) (hU : 1 ≤ U) (ha : 0 ≤ a) (hk : 1 ≤ k) (h : a * k ≤ b) :
    a ^ U * k ≤ b ^ U := by
  obtain ⟨n, rfl⟩ : ∃ n, U = n + 1 := ⟨U - 1, by omega⟩
  have hab : a ≤ b := le_trans (le_mul_of_one_le_right ha hk) h
  have h1 : a ^ n ≤ b ^ n := pow_le_pow_left₀ ha hab n
  calc a ^ (n + 1) * k = a ^ n * (a * k) := by ring
    _ ≤ b ^ n * b := mul_le_mul h1 h (by positivity) (pow_nonneg (ha.trans hab) n)
    _ = b ^ (n + 1) := by ring

/-- Abstract comparison `c X Y ≤ d X' Y'` from `X k ≤ X'`, `Y ≤ Y'`, `c ≤ d k`. -/
theorem gap_combine (c d k X Y X' Y' : ℤ) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hd : 0 ≤ d)
    (hX : X * k ≤ X') (hY : Y ≤ Y') (hc : c ≤ d * k) (hX'0 : 0 ≤ X') :
    c * X * Y ≤ d * X' * Y' := by
  have hXY : 0 ≤ X * Y := mul_nonneg hX0 hY0
  calc c * X * Y = c * (X * Y) := by ring
    _ ≤ (d * k) * (X * Y) := mul_le_mul_of_nonneg_right hc hXY
    _ = d * ((X * k) * Y) := by ring
    _ ≤ d * (X' * Y') := mul_le_mul_of_nonneg_left
        (mul_le_mul hX hY hY0 hX'0) hd
    _ = d * X' * Y' := by ring

theorem cD_split (w : List Bool) :
    cD w = (2048 : ℤ) ^ w.count false * 65536 ^ w.count true := by
  rw [cD_eq, ke_eq_count, pow_add, pow_mul, pow_mul]
  norm_num

/-- `0 ≤ B_w < D_w^2` for every nonempty word. -/
theorem cB_lt_sq (w : List Bool) (hw : w ≠ []) : cB w < cD w ^ 2 := by
  obtain ⟨h1, -⟩ := cB_upper w
  have hDpos := cD_pos w
  obtain ⟨U, hU⟩ : ∃ U, w.count false = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, w.count true = V := ⟨_, rfl⟩
  have hUV : 1 ≤ U ∨ 1 ≤ V := by
    cases w with
    | nil => exact absurd rfl hw
    | cons b w =>
      cases b
      · left; rw [← hU]; simp
      · right; rw [← hV]; simp
  have hsq : cD w ^ 2 = ((2048 : ℤ) ^ 2) ^ U * ((65536 : ℤ) ^ 2) ^ V := by
    rw [cD_split, hU, hV, mul_pow, ← pow_mul, ← pow_mul, mul_comm U, mul_comm V, pow_mul,
      pow_mul]
  rw [hU, hV] at h1
  have key : (1935360 : ℤ) * 2187 ^ U * 65536 ^ V ≤
      901693 * ((2048 : ℤ) ^ 2) ^ U * ((65536 : ℤ) ^ 2) ^ V := by
    rcases hUV with hU1 | hV1
    · exact gap_combine _ _ 1917 _ _ _ _ (by positivity) (by positivity) (by norm_num)
        (pow_gap _ _ _ U hU1 (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_left₀ (by norm_num) (by norm_num) V) (by norm_num) (by positivity)
    · have h2 : (65536 : ℤ) ^ V * 65536 ≤ ((65536 : ℤ) ^ 2) ^ V :=
        pow_gap _ _ _ V hV1 (by norm_num) (by norm_num) (by norm_num)
      have h3 : (2187 : ℤ) ^ U ≤ ((2048 : ℤ) ^ 2) ^ U :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) U
      have := gap_combine 1935360 901693 65536 (65536 ^ V) (2187 ^ U) (((65536 : ℤ) ^ 2) ^ V)
        (((2048 : ℤ) ^ 2) ^ U) (by positivity) (by positivity) (by norm_num) h2 h3
        (by norm_num) (by positivity)
      linarith
  rw [hsq]
  linarith


/-! ## Repeated blocks -/

/-- The weighted numerator `H [c₀, …, c_{n-1}] = Σ_j A^(n-1-j) D^j c_j`, by recursion. -/
def H (A D : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => A ^ xs.length * x + D * H A D xs

theorem flatten_data (A₀ D₀ : ℤ) :
    ∀ L : List (List Bool), (∀ x ∈ L, cA x = A₀ ∧ cD x = D₀) →
      cA L.flatten = A₀ ^ L.length ∧ cD L.flatten = D₀ ^ L.length ∧
        cB L.flatten = H A₀ D₀ (L.map cB) := by
  intro L
  induction L with
  | nil => intro _; simp [cA, cD, cB, H]
  | cons x L ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨hx1, hx2⟩ := h x List.mem_cons_self
    refine ⟨?_, ?_, ?_⟩
    · rw [List.flatten_cons, cA_append, h1, hx1, List.length_cons, pow_succ']
    · rw [List.flatten_cons, cD_append, h2, hx2, List.length_cons, pow_succ']
    · rw [List.flatten_cons, cB_append, h1, h3, hx2, List.map_cons, H, List.length_map]

theorem H_replicate (A D b : ℤ) (n : ℕ) :
    H A D (List.replicate n b) = b * ∑ j ∈ Finset.range n, A ^ (n - 1 - j) * D ^ j := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [List.replicate_succ, H, List.length_replicate, ih,
      FrozenGapSingleBlock.S_succ]
    ring

/-- `S_(n+1) = A S_n + D^n`. -/
theorem S_top' (A D : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), A ^ (n + 1 - 1 - j) * D ^ j =
      A * ∑ j ∈ Finset.range n, A ^ (n - 1 - j) * D ^ j + D ^ n := by
  rw [FrozenGapSingleBlock.S_top, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ]
  ring

/-! ## The Collatz corollary -/

/-- **One exceptional native block.** Distinct words `X ≠ Y` with the same letter counts and
`k ≥ 3`: the word `X^(k-1) Y` has no integer fixed point. -/
theorem single_block_no_fixed_point (X Y : List Bool) (hF : X.count false = Y.count false)
    (hT : X.count true = Y.count true) (hne : X ≠ Y) (k : ℕ) (hk : 3 ≤ k) :
    ¬ ∃ z : ℤ, wordMap ((List.replicate (k - 1) X).flatten ++ Y) (z : ℚ) = z := by
  rw [exists_int_fixed_iff]
  unfold Closes
  intro h
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [show n + 1 - 1 = n by omega] at h
  have hA : cA Y = cA X := cA_counts hF.symm hT.symm
  have hD : cD Y = cD X := cD_counts hF.symm hT.symm
  obtain ⟨f1, f2, f3⟩ := flatten_data (cA X) (cD X) (List.replicate n X)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact ⟨rfl, rfl⟩)
  rw [cA_append, cD_append, cB_append, f1, f2, f3, hA, hD, List.length_replicate,
    List.map_replicate, H_replicate] at h
  have hX : X ≠ [] := by
    rintro rfl
    exact hne (eq_nil_of_counts Y (by simpa using hF.symm) (by simpa using hT.symm)).symm
  have hY : Y ≠ [] := fun h0 => hne (by
    rw [h0]
    exact eq_nil_of_counts X (by simpa [h0] using hF) (by simpa [h0] using hT))
  have hcop : IsCoprime (cA X) (cD X) := by
    rw [cA_eq, cD_eq]
    exact (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow
  have hBne : cB X ≠ cB Y := cB_inj X Y hF hT hne
  have hA0 : 0 ≤ cA X := by rw [cA_eq]; positivity
  have hD1 : 1 ≤ cD X := cD_pos X
  have hsize : |cB Y - cB X| <
      ∑ j ∈ Finset.range (n + 1), cA X ^ (n + 1 - 1 - j) * cD X ^ j := by
    have h1 := cB_nonneg X
    have h2 := cB_nonneg Y
    have h3 := cB_lt_sq X hX
    have h4 := cB_lt_sq Y hY
    rw [hD] at h4
    obtain ⟨m, hm⟩ : ∃ m, n + 1 = m + 3 := ⟨n - 2, by omega⟩
    have h5 := FrozenGapSingleBlock.phi3_le_S (cA X) (cD X) m hA0 hD1
    rw [← hm] at h5
    have hDA : 0 ≤ cD X * cA X := mul_nonneg (by linarith) hA0
    rw [abs_sub_lt_iff]
    constructor <;> linarith [sq_nonneg (cA X)]
  apply FrozenGapSingleBlock.core (cA X) (cD X) (cB X) (cB Y) n hcop hBne hsize
  have e1 : cD X ^ (n + 1) - cA X ^ (n + 1) = cD X ^ n * cD X - cA X ^ n * cA X := by ring
  have e2 : (∑ j ∈ Finset.range (n + 1), cA X ^ (n + 1 - 1 - j) * cD X ^ j) * cB X +
      cD X ^ n * (cB Y - cB X) =
      cA X * (cB X * ∑ j ∈ Finset.range n, cA X ^ (n - 1 - j) * cD X ^ j) +
        cD X ^ n * cB Y := by
    rw [S_top']
    ring
  rw [e1, e2]
  exact h

/-- Non-vacuity and an exclusion: `X = 12`, `Y = 21`, `k = 4`: `12121221` has no integer fixed
point. -/
theorem single_block_example :
    ¬ ∃ z : ℤ, wordMap ((List.replicate (4 - 1) [false, true]).flatten ++ [true, false]) (z : ℚ) =
      z :=
  single_block_no_fixed_point [false, true] [true, false] (by simp) (by simp) (by simp) 4
    (by norm_num)

end FrozenGapSingleBlockCollatz

open BalancedFrozenGap in
theorem solution (X Y : List Bool) (hF : X.count false = Y.count false)
    (hT : X.count true = Y.count true) (hne : X ≠ Y) (k : ℕ) (hk : 3 ≤ k) :
    ¬ ∃ z : ℤ, wordMap ((List.replicate (k - 1) X).flatten ++ Y) (z : ℚ) = z :=
  FrozenGapSingleBlockCollatz.single_block_no_fixed_point X Y hF hT hne k hk
