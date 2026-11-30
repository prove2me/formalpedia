-- Prove2me | solution 1 for FrozenGapBackwardContext.separation
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:09:05.711862+00:00
-- url     : https://prove2.me/submissions/74aedcd3-2958-4b97-9520-976e4e37834b

import Mathlib

/-!
# Weighted backward-context dictionary for frozen-gap site sets

The frozen-gap letters act on integers by `x ↦ (2187 x + c₁) / 2048` (ternary clock `7`) and
`x ↦ (59049 x + c₂) / 65536` (ternary clock `10`); the Collatz offsets are `c₁ = 189`,
`c₂ = 5103`.  Let `s` be a finite set of integers in which every element has a predecessor in
`s` under one of the letters, and an integral image under one of the letters.

* `dictionary_count`: if no two distinct elements of `s` are congruent modulo `2^11 · 3^P`, then
  `#s ≤ 2 · 3^((P+9)·10/133)`, stated as `#s ^ 133 ≤ 2 ^ 133 * 3 ^ (10 (P + 9))`.
* `separation`: if `#s = n ≥ 5`, two distinct elements differ by more than `2^(-18.3) n^13.3`,
  stated as `n ^ 133 < 2 ^ 183 * (x - y) ^ 10`.

Proof.  Two elements with a common backward word of ternary clock `p` whose predecessors are
congruent modulo `3^j` are congruent modulo `3^(j+p)` (the denominators are powers of `2`); two
elements with a common next letter are congruent modulo `2^11` (the slopes are powers of `3`).
A subset pairwise incongruent modulo `3^P` splits by the letter of the predecessor into two sets
mapping injectively onto subsets pairwise incongruent modulo `3^(P-7)` and `3^(P-10)`.  With
`r = 10861/10000 < 3^(10/133)` and `r^3 + 1 ≤ r^10`, induction bounds it by `r^(P+9)`.  This is
the ternary prefix-free (Kraft) count with weights `3^(-7s)`, `3^(-10s)`, `s = 10/133`, with the
stopping-word tree unrolled into the induction.  Splitting `s` by its next letter gives the
factor `2`, and choosing the least `P` with `n^133 ≤ 2^133 3^(10(P+10))` gives the separation.
-/

namespace FrozenGapBackwardContext

lemma ratio_rec : (10861 / 10000 : ℚ) ^ 3 + 1 ≤ (10861 / 10000 : ℚ) ^ 10 := by norm_num

lemma one_le_ratio_pow (n : ℕ) : (1 : ℚ) ≤ (10861 / 10000 : ℚ) ^ n :=
  one_le_pow₀ (by norm_num)

lemma cop3a : IsCoprime (3 : ℤ) 2048 := ⟨683, -1, by norm_num⟩
lemma cop3b : IsCoprime (3 : ℤ) 65536 := ⟨-21845, 1, by norm_num⟩

/-- A subset pairwise incongruent modulo `3^0 = 1` has at most one element. -/
lemma card_le_one_of_pow_zero (T : Finset ℤ) (j : ℕ) (hj : j = 0)
    (hinc : ∀ x ∈ T, ∀ y ∈ T, (3 ^ j : ℤ) ∣ x - y → x = y) : T.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  apply hinc x hx y hy
  rw [hj, pow_zero]
  exact one_dvd _

/-- Exact 3-adic spacing: a common backward letter of ternary clock `p` lifts a congruence
modulo `3^j` on the predecessors to a congruence modulo `3^k`, `k ≤ j + p`. -/
lemma spacing (a c D : ℤ) (p j k : ℕ) (ha : a = 3 ^ p) (hD : IsCoprime (3 : ℤ) D)
    (hk : k ≤ j + p) (x y : ℤ) (hx : a ∣ D * x - c) (hy : a ∣ D * y - c)
    (h : (3 ^ j : ℤ) ∣ (D * x - c) / a - (D * y - c) / a) : (3 ^ k : ℤ) ∣ x - y := by
  have ex : (D * x - c) / a * a = D * x - c := Int.ediv_mul_cancel hx
  have ey : (D * y - c) / a * a = D * y - c := Int.ediv_mul_cancel hy
  have hcop : IsCoprime ((3 : ℤ) ^ k) D := hD.pow_left
  apply hcop.dvd_of_dvd_mul_left
  obtain ⟨m, hm⟩ := h
  have hpow : (3 : ℤ) ^ k ∣ 3 ^ j * 3 ^ p := by
    rw [← pow_add]
    exact pow_dvd_pow 3 hk
  obtain ⟨e, he⟩ := hpow
  refine ⟨m * e, ?_⟩
  have hax : D * (x - y) = ((D * x - c) / a - (D * y - c) / a) * a := by
    rw [sub_mul, ex, ey]
    ring
  rw [hax, hm, ha]
  linear_combination m * he

/-- One backward letter maps a pairwise-incongruent subset injectively onto a
pairwise-incongruent subset of `s`, lowering the ternary exponent by the letter's clock. -/
lemma image_step (s : Finset ℤ) (a c D : ℤ) (p k : ℕ) (ha : a = 3 ^ p)
    (hD : IsCoprime (3 : ℤ) D) (T : Finset ℤ)
    (hT : ∀ x ∈ T, a ∣ D * x - c ∧ (D * x - c) / a ∈ s)
    (hinc : ∀ x ∈ T, ∀ y ∈ T, (3 ^ k : ℤ) ∣ x - y → x = y) :
    T.image (fun x => (D * x - c) / a) ⊆ s ∧
    (T.image (fun x => (D * x - c) / a)).card = T.card ∧
    ∀ u ∈ T.image (fun x => (D * x - c) / a), ∀ v ∈ T.image (fun x => (D * x - c) / a),
      (3 ^ (k - p) : ℤ) ∣ u - v → u = v := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact (hT x hx).2
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxy' : (D * x - c) / a = (D * y - c) / a := hxy
    apply hinc x hx y hy
    apply spacing a c D p (k - p) k ha hD (by omega) x y (hT x hx).1 (hT y hy).1
    rw [hxy', sub_self]
    exact dvd_zero _
  · intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rw [hinc x hx y hy
      (spacing a c D p (k - p) k ha hD (by omega) x y (hT x hx).1 (hT y hy).1 huv)]

/-- The backward-closure hypothesis in division form. -/
lemma back_div (c₁ c₂ : ℤ) (s : Finset ℤ)
    (hback : ∀ x ∈ s, ∃ y ∈ s, 2048 * x = 2187 * y + c₁ ∨ 65536 * x = 59049 * y + c₂) :
    ∀ x ∈ s, (2187 ∣ 2048 * x - c₁ ∧ (2048 * x - c₁) / 2187 ∈ s) ∨
      (59049 ∣ 65536 * x - c₂ ∧ (65536 * x - c₂) / 59049 ∈ s) := by
  intro x hx
  obtain ⟨y, hy, h | h⟩ := hback x hx
  · left
    have e : (2048 * x - c₁) / 2187 = y := by omega
    exact ⟨⟨y, by linarith⟩, by rw [e]; exact hy⟩
  · right
    have e : (65536 * x - c₂) / 59049 = y := by omega
    exact ⟨⟨y, by linarith⟩, by rw [e]; exact hy⟩

/-- The ternary counting recursion: a subset of `s` pairwise incongruent modulo `3^P` has at
most `r^(P+9)` elements, `r = 10861/10000`. -/
theorem back_bound (c₁ c₂ : ℤ) (s : Finset ℤ)
    (hback : ∀ x ∈ s, (2187 ∣ 2048 * x - c₁ ∧ (2048 * x - c₁) / 2187 ∈ s) ∨
      (59049 ∣ 65536 * x - c₂ ∧ (65536 * x - c₂) / 59049 ∈ s)) (P : ℕ) :
    ∀ T : Finset ℤ, T ⊆ s → (∀ x ∈ T, ∀ y ∈ T, (3 ^ P : ℤ) ∣ x - y → x = y) →
      (T.card : ℚ) ≤ (10861 / 10000 : ℚ) ^ (P + 9) := by
  induction P using Nat.strong_induction_on with
  | _ P ih =>
  intro T hTs hinc
  have hsub : ∀ (K : ℕ) (U : Finset ℤ), U ⊆ s → 0 < K →
      (∀ u ∈ U, ∀ v ∈ U, (3 ^ (P - K) : ℤ) ∣ u - v → u = v) →
      (U.card : ℚ) ≤ (10861 / 10000 : ℚ) ^ (P + 9 - K) := by
    intro K U hUs hK hU
    rcases Nat.eq_zero_or_pos (P - K) with h0 | hpos
    · have h1 : U.card ≤ 1 := card_le_one_of_pow_zero U (P - K) h0 hU
      calc (U.card : ℚ) ≤ 1 := by exact_mod_cast h1
        _ ≤ _ := one_le_ratio_pow _
    · have hb := ih (P - K) (by omega) U hUs hU
      have e : P - K + 9 = P + 9 - K := by omega
      rw [e] at hb
      exact hb
  rcases Nat.eq_zero_or_pos P with hP0 | hPpos
  · have h1 : T.card ≤ 1 := card_le_one_of_pow_zero T P hP0 hinc
    calc (T.card : ℚ) ≤ 1 := by exact_mod_cast h1
      _ ≤ _ := one_le_ratio_pow _
  · set T1 := T.filter (fun x => 2187 ∣ 2048 * x - c₁ ∧ (2048 * x - c₁) / 2187 ∈ s)
    set T2 := T.filter (fun x => ¬ (2187 ∣ 2048 * x - c₁ ∧ (2048 * x - c₁) / 2187 ∈ s))
    have hcard : T1.card + T2.card = T.card := Finset.card_filter_add_card_filter_not _
    have hinc1 : ∀ x ∈ T1, ∀ y ∈ T1, (3 ^ P : ℤ) ∣ x - y → x = y := fun x hx y hy =>
      hinc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    have hinc2 : ∀ x ∈ T2, ∀ y ∈ T2, (3 ^ P : ℤ) ∣ x - y → x = y := fun x hx y hy =>
      hinc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    obtain ⟨hs1, hc1, hi1⟩ := image_step s 2187 c₁ 2048 7 P (by norm_num) cop3a T1
      (fun x hx => (Finset.mem_filter.mp hx).2) hinc1
    obtain ⟨hs2, hc2, hi2⟩ := image_step s 59049 c₂ 65536 10 P (by norm_num) cop3b T2
      (fun x hx => (hback x (hTs (Finset.mem_filter.mp hx).1)).resolve_left
        (Finset.mem_filter.mp hx).2) hinc2
    have b1 := hsub 7 _ hs1 (by norm_num) hi1
    have b2 := hsub 10 _ hs2 (by norm_num) hi2
    rw [hc1] at b1
    rw [hc2] at b2
    obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
    have e1 : m + 1 + 9 - 7 = m + 3 := by omega
    have e2 : m + 1 + 9 - 10 = m := by omega
    rw [e1] at b1
    rw [e2] at b2
    have hr : (0 : ℚ) ≤ (10861 / 10000 : ℚ) ^ m := by positivity
    calc (T.card : ℚ) = (T1.card : ℚ) + T2.card := by exact_mod_cast hcard.symm
      _ ≤ (10861 / 10000 : ℚ) ^ (m + 3) + (10861 / 10000 : ℚ) ^ m := add_le_add b1 b2
      _ = (10861 / 10000 : ℚ) ^ m * ((10861 / 10000 : ℚ) ^ 3 + 1) := by ring
      _ ≤ (10861 / 10000 : ℚ) ^ m * (10861 / 10000 : ℚ) ^ 10 :=
          mul_le_mul_of_nonneg_left ratio_rec hr
      _ = (10861 / 10000 : ℚ) ^ (m + 1 + 9) := by ring

/-- Elements with a common next letter are congruent modulo `2^11`. -/
lemma fwd_two (c₁ c₂ x y : ℤ)
    (h : (2048 ∣ 2187 * x + c₁ ∧ 2048 ∣ 2187 * y + c₁) ∨
      (65536 ∣ 59049 * x + c₂ ∧ 65536 ∣ 59049 * y + c₂)) : (2048 : ℤ) ∣ x - y := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hd := dvd_sub hx hy
    rw [show 2187 * x + c₁ - (2187 * y + c₁) = 2187 * (x - y) by ring] at hd
    exact (show IsCoprime (2048 : ℤ) 2187 from ⟨236, -221, by norm_num⟩).dvd_of_dvd_mul_left hd
  · have hd := dvd_sub hx hy
    rw [show 59049 * x + c₂ - (59049 * y + c₂) = 59049 * (x - y) by ring] at hd
    have h16 := (show IsCoprime (65536 : ℤ) 59049 from
      ⟨52222, -57959, by norm_num⟩).dvd_of_dvd_mul_left hd
    exact (show (2048 : ℤ) ∣ 65536 from ⟨32, by norm_num⟩).trans h16

lemma ratio_pow133' : (10861 / 10000 : ℚ) ^ 133 ≤ ((59049 : ℕ) : ℚ) := by norm_num

/-- `n ≤ a r^(P+9)` and `r^133 ≤ b` give `n^133 ≤ a^133 b^(P+9)`, with all numerals abstracted. -/
lemma power_bound (n P a b : ℕ) (r : ℚ) (hr0 : 0 ≤ r) (hr : r ^ 133 ≤ (b : ℚ))
    (hn : (n : ℚ) ≤ (a : ℚ) * r ^ (P + 9)) : n ^ 133 ≤ a ^ 133 * b ^ (P + 9) := by
  have h1 : (n : ℚ) ^ 133 ≤ ((a : ℚ) * r ^ (P + 9)) ^ 133 :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) hn 133
  rw [mul_pow, ← pow_mul, mul_comm (P + 9) 133, pow_mul] at h1
  have h3 : (r ^ 133) ^ (P + 9) ≤ (b : ℚ) ^ (P + 9) := pow_le_pow_left₀ (pow_nonneg hr0 _) hr _
  have h4 : (n : ℚ) ^ 133 ≤ (a : ℚ) ^ 133 * (b : ℚ) ^ (P + 9) :=
    h1.trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg (Nat.cast_nonneg a) _))
  have h5 : ((n ^ 133 : ℕ) : ℚ) ≤ ((a ^ 133 * b ^ (P + 9) : ℕ) : ℚ) := by
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    exact h4
  exact Nat.cast_le.mp h5

/-- **Weighted dictionary count.**  If no two distinct elements of `s` are congruent modulo
`2^11 · 3^P`, then `#s ≤ 2 · 3^(10 (P+9) / 133)`. -/
theorem dictionary_count (c₁ c₂ : ℤ) (s : Finset ℤ)
    (hback : ∀ x ∈ s, ∃ y ∈ s, 2048 * x = 2187 * y + c₁ ∨ 65536 * x = 59049 * y + c₂)
    (hfwd : ∀ x ∈ s, 2048 ∣ 2187 * x + c₁ ∨ 65536 ∣ 59049 * x + c₂) (P : ℕ)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, (2 ^ 11 * 3 ^ P : ℤ) ∣ x - y → x = y) :
    s.card ^ 133 ≤ 2 ^ 133 * 3 ^ (10 * (P + 9)) := by
  have hb := back_div c₁ c₂ s hback
  set S1 := s.filter (fun x => 2048 ∣ 2187 * x + c₁)
  set S2 := s.filter (fun x => ¬ 2048 ∣ 2187 * x + c₁)
  have hcard : S1.card + S2.card = s.card := Finset.card_filter_add_card_filter_not _
  have hcop : IsCoprime ((2 : ℤ) ^ 11) (3 ^ P) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  have lift : ∀ x ∈ s, ∀ y ∈ s, (2048 : ℤ) ∣ x - y → (3 ^ P : ℤ) ∣ x - y → x = y := by
    intro x hx y hy h2 h3
    apply hsep x hx y hy
    exact hcop.mul_dvd (by norm_num; exact h2) h3
  have inc1 : ∀ x ∈ S1, ∀ y ∈ S1, (3 ^ P : ℤ) ∣ x - y → x = y := by
    intro x hx y hy h3
    obtain ⟨hxs, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys, hy2⟩ := Finset.mem_filter.mp hy
    exact lift x hxs y hys (fwd_two c₁ c₂ x y (Or.inl ⟨hx2, hy2⟩)) h3
  have inc2 : ∀ x ∈ S2, ∀ y ∈ S2, (3 ^ P : ℤ) ∣ x - y → x = y := by
    intro x hx y hy h3
    obtain ⟨hxs, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys, hy2⟩ := Finset.mem_filter.mp hy
    exact lift x hxs y hys (fwd_two c₁ c₂ x y
      (Or.inr ⟨(hfwd x hxs).resolve_left hx2, (hfwd y hys).resolve_left hy2⟩)) h3
  have b1 := back_bound c₁ c₂ s hb P S1 (Finset.filter_subset _ _) inc1
  have b2 := back_bound c₁ c₂ s hb P S2 (Finset.filter_subset _ _) inc2
  have hs : (s.card : ℚ) ≤ ((2 : ℕ) : ℚ) * (10861 / 10000 : ℚ) ^ (P + 9) := by
    calc (s.card : ℚ) = (S1.card : ℚ) + S2.card := by exact_mod_cast hcard.symm
      _ ≤ (10861 / 10000 : ℚ) ^ (P + 9) + (10861 / 10000 : ℚ) ^ (P + 9) := add_le_add b1 b2
      _ = ((2 : ℕ) : ℚ) * (10861 / 10000 : ℚ) ^ (P + 9) := by push_cast; ring
  have h := power_bound s.card P 2 59049 (10861 / 10000 : ℚ) (by norm_num) ratio_pow133' hs
  rw [pow_mul, show (3 : ℕ) ^ 10 = 59049 by norm_num]
  exact h

/-- **Separation.**  A set of `n ≥ 5` such integers has two distinct elements `x`, `y` with
`|x - y| > 2^(-18.3) n^13.3`. -/
theorem separation (c₁ c₂ : ℤ) (s : Finset ℤ)
    (hback : ∀ x ∈ s, ∃ y ∈ s, 2048 * x = 2187 * y + c₁ ∨ 65536 * x = 59049 * y + c₂)
    (hfwd : ∀ x ∈ s, 2048 ∣ 2187 * x + c₁ ∨ 65536 ∣ 59049 * x + c₂) (hn : 5 ≤ s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ (s.card : ℤ) ^ 133 < 2 ^ 183 * (x - y) ^ 10 := by
  classical
  have hex : ∃ P : ℕ, s.card ^ 133 ≤ 2 ^ 133 * 3 ^ (10 * (P + 10)) := by
    refine ⟨s.card ^ 133, ?_⟩
    have h1 : s.card ^ 133 < 3 ^ (s.card ^ 133) := Nat.lt_pow_self (by norm_num)
    have h2 : 3 ^ (s.card ^ 133) ≤ 3 ^ (10 * (s.card ^ 133 + 10)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 3 ^ (10 * (s.card ^ 133 + 10)) ≤ 2 ^ 133 * 3 ^ (10 * (s.card ^ 133 + 10)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  obtain ⟨hP, hmin⟩ : s.card ^ 133 ≤ 2 ^ 133 * 3 ^ (10 * (Nat.find hex + 10)) ∧
      2 ^ 133 * 3 ^ (10 * (Nat.find hex + 9)) < s.card ^ 133 := by
    refine ⟨Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      have h5 : 5 ^ 133 ≤ s.card ^ 133 := Nat.pow_le_pow_left hn 133
      have hc : 2 ^ 133 * 3 ^ (10 * (0 + 9)) < 5 ^ 133 := by norm_num
      omega
    · have hm := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 10 = Nat.find hex + 9 by omega] at hm
      omega
  set P := Nat.find hex
  have hnot : ¬ ∀ x ∈ s, ∀ y ∈ s, (2 ^ 11 * 3 ^ P : ℤ) ∣ x - y → x = y := fun h =>
    absurd (dictionary_count c₁ c₂ s hback hfwd P h) (not_le.mpr hmin)
  push_neg at hnot
  obtain ⟨x, hx, y, hy, hdvd, hxy⟩ := hnot
  refine ⟨x, hx, y, hy, hxy, ?_⟩
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hxy
    linarith
  have ht2 : (1 : ℤ) ≤ t ^ 2 := by
    have := sq_pos_of_ne_zero ht0
    omega
  have hX : (0 : ℤ) < 3 ^ (10 * P) := by positivity
  have hsq : ((2 : ℤ) ^ 11 * 3 ^ P) ^ 2 ≤ (x - y) ^ 2 := by
    rw [ht, mul_pow]
    nlinarith [sq_nonneg ((2 : ℤ) ^ 11 * 3 ^ P)]
  have h10 : (2 : ℤ) ^ 110 * 3 ^ (10 * P) ≤ (x - y) ^ 10 := by
    have := pow_le_pow_left₀ (by positivity) hsq 5
    calc (2 : ℤ) ^ 110 * 3 ^ (10 * P) = (((2 : ℤ) ^ 11 * 3 ^ P) ^ 2) ^ 5 := by
          rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
          ring_nf
      _ ≤ ((x - y) ^ 2) ^ 5 := this
      _ = (x - y) ^ 10 := by rw [← pow_mul]
  have hPz : (s.card : ℤ) ^ 133 ≤ 2 ^ 133 * 3 ^ (10 * (P + 10)) := by exact_mod_cast hP
  have e : (3 : ℤ) ^ (10 * (P + 10)) = 3 ^ 100 * 3 ^ (10 * P) := by
    rw [← pow_add]
    ring_nf
  rw [e] at hPz
  have h100 : (3 : ℤ) ^ 100 < 2 ^ 160 := by norm_num
  calc (s.card : ℤ) ^ 133 ≤ 2 ^ 133 * (3 ^ 100 * 3 ^ (10 * P)) := hPz
    _ < 2 ^ 133 * (2 ^ 160 * 3 ^ (10 * P)) := by gcongr
    _ = 2 ^ 183 * (2 ^ 110 * 3 ^ (10 * P)) := by ring
    _ ≤ 2 ^ 183 * (x - y) ^ 10 := by gcongr

/-- Non-vacuity: the five-cycle `-2^44 → … → -2^44` of the word `11112` with offsets
`c₁ = 0`, `c₂ = 197930213066145113` satisfies both closure hypotheses and `#s = 5`. -/
example :
    (∀ x ∈ ({-17592186044416, -18786186952704, -20061226008576, -21422803359744,
        -22876792454961} : Finset ℤ),
      ∃ y ∈ ({-17592186044416, -18786186952704, -20061226008576, -21422803359744,
        -22876792454961} : Finset ℤ),
        2048 * x = 2187 * y + 0 ∨ 65536 * x = 59049 * y + 197930213066145113) ∧
    (∀ x ∈ ({-17592186044416, -18786186952704, -20061226008576, -21422803359744,
        -22876792454961} : Finset ℤ),
      2048 ∣ 2187 * x + 0 ∨ 65536 ∣ 59049 * x + 197930213066145113) ∧
    5 ≤ ({-17592186044416, -18786186952704, -20061226008576, -21422803359744,
        -22876792454961} : Finset ℤ).card := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨-22876792454961, by simp, Or.inr (by norm_num)⟩
    · exact ⟨-17592186044416, by simp, Or.inl (by norm_num)⟩
    · exact ⟨-18786186952704, by simp, Or.inl (by norm_num)⟩
    · exact ⟨-20061226008576, by simp, Or.inl (by norm_num)⟩
    · exact ⟨-21422803359744, by simp, Or.inl (by norm_num)⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  · rfl

/-- The Collatz frozen-gap offsets `189`, `5103`. -/
theorem separation_collatz (s : Finset ℤ)
    (hback : ∀ x ∈ s, ∃ y ∈ s, 2048 * x = 2187 * y + 189 ∨ 65536 * x = 59049 * y + 5103)
    (hfwd : ∀ x ∈ s, 2048 ∣ 2187 * x + 189 ∨ 65536 ∣ 59049 * x + 5103) (hn : 5 ≤ s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ (s.card : ℤ) ^ 133 < 2 ^ 183 * (x - y) ^ 10 :=
  separation 189 5103 s hback hfwd hn

end FrozenGapBackwardContext

theorem solution (c₁ c₂ : ℤ) (s : Finset ℤ)
    (hback : ∀ x ∈ s, ∃ y ∈ s, 2048 * x = 2187 * y + c₁ ∨ 65536 * x = 59049 * y + c₂)
    (hfwd : ∀ x ∈ s, 2048 ∣ 2187 * x + c₁ ∨ 65536 ∣ 59049 * x + c₂) (hn : 5 ≤ s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ (s.card : ℤ) ^ 133 < 2 ^ 183 * (x - y) ^ 10 :=
  FrozenGapBackwardContext.separation c₁ c₂ s hback hfwd hn
