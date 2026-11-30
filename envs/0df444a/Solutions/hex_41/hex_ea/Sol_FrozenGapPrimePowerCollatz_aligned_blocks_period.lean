-- Prove2me | solution 1 for FrozenGapPrimePowerCollatz.aligned_blocks_period
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:24:28.967767+00:00
-- url     : https://prove2.me/submissions/a59bdf74-1349-45d4-b4e5-280d79d764d1

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# Aligned arrangements of two equal-count blocks

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), let `X`, `Y` be words with
the same letter counts, so both have slope `A = 3^p` and denominator `D = 2^K`
(`p = 7U + 10V`, `K = 11U + 16V`), with `A < D`, and integer intercepts
`B_X = 2^K F_X(0)`, `B_Y = 2^K F_Y(0)`. Arrange them along a mask `v` of length `q m`
(`true ↦ Y`, `false ↦ X`). Main result (`aligned_blocks_period`): if the expanded word has an
integer fixed point and `gcd(Φ, B_Y - B_X) < D - A`, where `Φ = Σ_{j<q} A^((q-1-j) m) D^(j m)`
(for `q m = p^r`, `m = p^(r-1)` this is `Φ_{p^r}(D, A)`), then `v` has period `m`.

Proof. The expanded word has slope `A^k`, denominator `D^k` and intercept `B_X S_k + c T`
(`k = q m`, `c = B_Y - B_X`, `S_k = Σ_i A^(k-1-i) D^i`, `T = Σ_{v_i} A^(k-1-i) D^i`), and
`D^k - A^k = (D - A) S_k`. An integer fixed point gives `S_k ∣ c T`, and `Φ ∣ S_k`
(split `S_k` into blocks of length `m`). The block-period obstruction (`block_period_of_dvd`,
proved here in full) then gives period `m`.

The rotation-carry method follows Mahler (rStation 4, v1) and K. Knight, "Collatz high cycles
do not exist", Discrete Mathematics (2026).
-/


namespace FrozenGapPrimePowerCollatz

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

theorem wordMap_single_one (x : ℚ) : wordMap [false] x = (2187 * x + 189) / 2048 := rfl

theorem wordMap_single_two (x : ℚ) : wordMap [true] x = (59049 * x + 5103) / 65536 := rfl

theorem wordMap_append (u v : List Bool) (x : ℚ) :
    wordMap (u ++ v) x = wordMap v (wordMap u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => exact ih _

/-- An example: the mechanical word of slope `2/5` and intercept `0` is `11212`. -/
theorem mech_example : mech 2 5 0 = [false, false, true, false, true] := by decide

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

theorem delta_ne_zero {w : List Bool} (hw : w ≠ []) : cD w - cA w ≠ 0 := by
  intro h
  have := (delta_coprime hw 1).1
  rw [h, isCoprime_zero_left, Int.isUnit_iff] at this
  norm_num at this

/-- Closing is invariant under rotation. -/
theorem closes_comm {u v : List Bool} (h : Closes (u ++ v)) : Closes (v ++ u) := by
  by_cases hv : v = []
  · subst hv; simpa using h
  have hne : u ++ v ≠ [] := by simp [hv]
  have hc := (delta_coprime hne (pe v)).2
  rw [← cA_eq] at hc
  unfold Closes at *
  have hΔ : cD (v ++ u) - cA (v ++ u) = cD (u ++ v) - cA (u ++ v) := by
    simp only [cA_append, cD_append]; ring
  rw [hΔ]
  apply hc.dvd_of_dvd_mul_left
  have key : cA v * cB (v ++ u) =
      cD v * cB (u ++ v) - (cD (u ++ v) - cA (u ++ v)) * cB v := by
    simp only [cA_append, cD_append, cB_append]; ring
  rw [key]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)

/-! ## Weighted sums -/

theorem sum_succ (x y : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), x ^ (n + 1 - 1 - j) * y ^ j * f j =
      x ^ n * f 0 + y * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j * f (j + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, pow_succ]
    ring

theorem S_succ (x y : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), x ^ (n + 1 - 1 - j) * y ^ j =
      x ^ n + y * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, pow_succ]
    ring

/-- `(y - x) Σ_{j<n} x^(n-1-j) y^j = y^n - x^n`. -/
theorem geom (x y : ℤ) (n : ℕ) :
    (y - x) * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j = y ^ n - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    linear_combination y * ih

/-- A vanishing weighted sum with small digits has zero digits. -/
theorem digits_zero (x y : ℤ) (hcop : IsCoprime y x) :
    ∀ (n : ℕ) (e : ℕ → ℤ), (∀ j, j < n → |e j| < y) →
      ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j * e j = 0 → ∀ j, j < n → e j = 0 := by
  intro n
  induction n with
  | zero => intro e _ _ j hj; omega
  | succ n ih =>
    intro e he hsum j hj
    rw [sum_succ] at hsum
    have hy : 0 < y := lt_of_le_of_lt (abs_nonneg _) (he 0 (by omega))
    have h0 : y ∣ x ^ n * e 0 :=
      ⟨-∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j * e (j + 1), by linarith⟩
    have e0 : e 0 = 0 :=
      Int.eq_zero_of_abs_lt_dvd (hcop.pow_right.dvd_of_dvd_mul_left h0) (he 0 (by omega))
    rw [e0, mul_zero, zero_add] at hsum
    have hrest := (mul_eq_zero.mp hsum).resolve_left hy.ne'
    have := ih (fun j => e (j + 1)) (fun j hj => he (j + 1) (by omega)) hrest
    cases j with
    | zero => exact e0
    | succ j => exact this j (by omega)

/-- Splitting a weighted sum of length `q m` into `q` blocks of length `m`. -/
theorem block_sum (A D : ℤ) (m : ℕ) :
    ∀ (q : ℕ) (f : ℕ → ℤ), ∑ i ∈ Finset.range (q * m), A ^ (q * m - 1 - i) * D ^ i * f i =
      ∑ j ∈ Finset.range q, (A ^ m) ^ (q - 1 - j) * (D ^ m) ^ j *
        ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * f (j * m + t) := by
  intro q
  induction q with
  | zero => intro f; simp
  | succ q ih =>
    intro f
    rw [show (q + 1) * m = m + q * m by ring, Finset.sum_range_add, sum_succ (A ^ m) (D ^ m)]
    have h1 : ∑ x ∈ Finset.range m, A ^ (m + q * m - 1 - x) * D ^ x * f x =
        (A ^ m) ^ q * ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * f (0 * m + t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [show m + q * m - 1 - t = q * m + (m - 1 - t) by omega, pow_add, ← pow_mul,
        zero_mul, zero_add, mul_comm m q]
      ring
    have h2 : ∑ x ∈ Finset.range (q * m), A ^ (m + q * m - 1 - (m + x)) * D ^ (m + x) * f (m + x) =
        D ^ m * ∑ i ∈ Finset.range (q * m), A ^ (q * m - 1 - i) * D ^ i * f (m + i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show m + q * m - 1 - (m + i) = q * m - 1 - i by omega, pow_add]
      ring
    rw [h1, h2, ih (fun i => f (m + i))]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [show m + (j * m + t) = (j + 1) * m + t by ring]

/-! ## The abstract theorem -/

/-- **Block-period obstruction.** If `Φ ∣ c T` and `gcd(Φ, c) < D - A`, the mask `v` has
period `m` on `[0, q m)`. -/
theorem block_period_of_dvd (A D c : ℤ) (q m : ℕ) (v : ℕ → Bool) (hA : 0 < A) (hAD : A < D)
    (hcop : IsCoprime A D) (hq : 2 ≤ q) (hm : 0 < m)
    (hsmall : (Int.gcd (∑ j ∈ Finset.range q, A ^ ((q - 1 - j) * m) * D ^ (j * m)) c : ℤ) < D - A)
    (hdiv : (∑ j ∈ Finset.range q, A ^ ((q - 1 - j) * m) * D ^ (j * m)) ∣
      c * ∑ i ∈ Finset.range (q * m), (if v i then A ^ (q * m - 1 - i) * D ^ i else 0)) :
    ∀ i, i + m < q * m → v i = v (i + m) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hD : 0 < D := by linarith
  have hδ : 0 < D - A := by linarith
  -- letters as integers
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, ∀ i, f i = if v i then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hf01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := fun i => by rw [hf]; split_ifs <;> norm_num
  -- block values
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = A ^ m := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = D ^ m := ⟨_, rfl⟩
  obtain ⟨Sm, hSm⟩ : ∃ Sm : ℤ, Sm = ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ,
      ∀ j, F j = ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * f (j * m + t) := ⟨_, fun _ => rfl⟩
  have hFb : ∀ j, 0 ≤ F j ∧ F j ≤ Sm := by
    intro j
    rw [hF, hSm]
    constructor
    · exact Finset.sum_nonneg (fun t _ => mul_nonneg (by positivity) (hf01 _).1)
    · apply Finset.sum_le_sum
      intro t _
      have := (hf01 (j * m + t)).2
      have h0 : 0 ≤ A ^ (m - 1 - t) * D ^ t := by positivity
      nlinarith
  have hgeomm : (D - A) * Sm = d - a := by rw [hSm, ha, hd]; exact geom A D m
  have hSm0 : 0 ≤ Sm := by rw [hSm]; exact Finset.sum_nonneg (fun t _ => by positivity)
  have ha0 : 0 < a := by rw [ha]; positivity
  have had : a < d := by rw [ha, hd]; exact pow_lt_pow_left₀ hAD hA.le hm.ne'
  have hda : IsCoprime d a := by rw [ha, hd]; exact hcop.symm.pow
  have hd0 : 0 < d := by linarith
  have hw : ∀ i j : ℕ, 0 ≤ a ^ i * d ^ j := fun i j =>
    mul_nonneg (pow_nonneg ha0.le _) (pow_nonneg hd0.le _)
  -- the mask sum in blocks
  have hT : ∑ i ∈ Finset.range ((q' + 1) * m), (if v i then A ^ ((q' + 1) * m - 1 - i) * D ^ i else 0)
      = ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j * F j := by
    have e1 : ∑ i ∈ Finset.range ((q' + 1) * m),
        (if v i then A ^ ((q' + 1) * m - 1 - i) * D ^ i else 0) =
        ∑ i ∈ Finset.range ((q' + 1) * m), A ^ ((q' + 1) * m - 1 - i) * D ^ i * f i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hf]
      split_ifs <;> ring
    rw [e1, block_sum A D m (q' + 1) f]
    apply Finset.sum_congr rfl
    intro j _
    rw [hF j, ha, hd]
  have hΦ : ∑ j ∈ Finset.range (q' + 1), A ^ ((q' + 1 - 1 - j) * m) * D ^ (j * m) =
      ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [ha, hd, ← pow_mul, ← pow_mul, mul_comm m, mul_comm m]
  rw [hT, hΦ] at hdiv
  rw [hΦ] at hsmall
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℤ, Φ = ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = ∑ j ∈ Finset.range q', a ^ (q' - 1 - j) * d ^ j := ⟨_, rfl⟩
  have hΦR : Φ = d ^ q' + a * R := by
    rw [hΦdef, hR, Finset.sum_range_succ, Finset.mul_sum, add_comm]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show q' + 1 - 1 - j = (q' - 1 - j) + 1 by omega, pow_succ]
      ring
  have hR0 : 0 ≤ R := by rw [hR]; exact Finset.sum_nonneg (fun j _ => hw _ _)
  have hgeomq : (d - a) * R = d ^ q' - a ^ q' := by rw [hR]; exact geom a d q'
  rw [← hΦdef] at hdiv hsmall
  -- the remainder `H`
  obtain ⟨H, hH⟩ : ∃ H : ℤ, H = ∑ j ∈ Finset.range q', a ^ (q' - 1 - j) * d ^ j * (F j - F q') :=
    ⟨_, rfl⟩
  have hTdec : ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j * F j =
      F q' * Φ + a * H := by
    have key : ∑ j ∈ Finset.range q', a ^ (q' + 1 - 1 - j) * d ^ j * F j =
        F q' * ∑ j ∈ Finset.range q', a ^ (q' + 1 - 1 - j) * d ^ j + a * H := by
      rw [hH, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show q' + 1 - 1 - j = (q' - 1 - j) + 1 by omega, pow_succ]
      ring
    rw [hΦdef, Finset.sum_range_succ, Finset.sum_range_succ, key]
    ring
  rw [hTdec] at hdiv
  -- `Φ` is coprime to `a`, so `Φ ∣ c H`
  have hΦa : IsCoprime Φ a := by
    obtain ⟨u, w, huw⟩ := hda.pow_left (m := q')
    refine ⟨u, w - u * R, ?_⟩
    rw [hΦR]
    linear_combination huw
  have hΦcH : Φ ∣ c * H := by
    have h1 : Φ ∣ a * (c * H) := by
      have h2 : Φ ∣ c * (F q' * Φ + a * H) - c * F q' * Φ := dvd_sub hdiv (dvd_mul_left _ _)
      rw [show c * (F q' * Φ + a * H) - c * F q' * Φ = a * (c * H) by ring] at h2
      exact h2
    exact hΦa.dvd_of_dvd_mul_left h1
  -- size of `H`
  have hdq : d ^ q' ≤ Φ := by
    rw [hΦR]
    have : 0 ≤ a * R := mul_nonneg ha0.le hR0
    linarith
  have hHabs : (D - A) * |H| ≤ d ^ q' - a ^ q' := by
    have h1 : |H| ≤ Sm * R := by
      rw [hH, hR, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [abs_mul, abs_of_nonneg (hw (q' - 1 - j) j)]
      have hG : |F j - F q'| ≤ Sm := by
        rw [abs_le]
        constructor <;> linarith [hFb j, hFb q']
      have h0 := hw (q' - 1 - j) j
      nlinarith
    calc (D - A) * |H| ≤ (D - A) * (Sm * R) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ = (d - a) * R := by rw [← hgeomm]; ring
      _ = d ^ q' - a ^ q' := hgeomq
  have hH0 : H = 0 := by
    by_contra hne
    have hΦpos : 0 < Φ := lt_of_lt_of_le (pow_pos hd0 _) hdq
    -- `Φ ∣ gcd(Φ, c) · |H|`
    have hdvd : Φ.natAbs ∣ Int.gcd Φ c * H.natAbs := by
      have h1 : ((Φ.natAbs : ℕ) : ℤ) ∣ c * H := Int.natAbs_dvd.mpr hΦcH
      have h2 : ((Φ.natAbs : ℕ) : ℤ) ∣ Φ * H := Int.natAbs_dvd.mpr (dvd_mul_right _ _)
      have h3 := Int.dvd_gcd h1 h2
      rw [Int.gcd_mul_right, Int.gcd_comm] at h3
      exact h3
    have hle : Φ.natAbs ≤ Int.gcd Φ c * H.natAbs :=
      Nat.le_of_dvd (Nat.mul_pos (Int.gcd_pos_of_ne_zero_left _ hΦpos.ne') (Int.natAbs_pos.mpr hne))
        hdvd
    have hleZ : Φ ≤ (Int.gcd Φ c : ℤ) * |H| := by
      have := (Nat.cast_le (α := ℤ)).mpr hle
      push_cast [Int.natCast_natAbs, abs_of_pos hΦpos] at this
      exact this
    have hHpos : 0 < |H| := abs_pos.mpr hne
    have : (Int.gcd Φ c : ℤ) * |H| < (D - A) * |H| := mul_lt_mul_of_pos_right hsmall hHpos
    have : 0 ≤ a ^ q' := pow_nonneg ha0.le _
    linarith
  -- block values agree
  have hSmd : Sm < d := by nlinarith
  have hG : ∀ j, j < q' → F j - F q' = 0 := by
    apply digits_zero a d hda q' (fun j => F j - F q')
    · intro j _
      rw [abs_lt]
      constructor <;> linarith [hFb j, hFb q']
    · rw [← hH, hH0]
  -- letters agree
  have hlet : ∀ j, j < q' → ∀ t, t < m → f (j * m + t) = f (q' * m + t) := by
    intro j hj
    have h1 : ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * (f (j * m + t) - f (q' * m + t)) = 0 := by
      have := hG j hj
      rw [hF, hF, ← Finset.sum_sub_distrib] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro t _
      ring
    have hDA : IsCoprime D A := hcop.symm
    have h2 := digits_zero A D hDA m (fun t => f (j * m + t) - f (q' * m + t))
      (fun t _ => by
        rw [abs_lt]
        constructor <;> linarith [hf01 (j * m + t), hf01 (q' * m + t)]) h1
    intro t ht
    have := h2 t ht
    linarith
  have hlet' : ∀ j, j ≤ q' → ∀ t, t < m → f (j * m + t) = f (q' * m + t) := by
    intro j hj t ht
    rcases Nat.lt_or_ge j q' with h | h
    · exact hlet j h t ht
    · rw [show j = q' by omega]
  intro i hi
  have hfi : f i = f (i + m) := by
    obtain ⟨j, t, hjt, htm⟩ : ∃ j t, i = j * m + t ∧ t < m :=
      ⟨i / m, i % m, by rw [mul_comm]; exact (Nat.div_add_mod i m).symm, Nat.mod_lt _ hm⟩
    have hj : j < q' := by
      have : j * m < q' * m := by
        have : (q' + 1) * m = q' * m + m := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    rw [hjt, show j * m + t + m = (j + 1) * m + t by ring, hlet' j hj.le t htm,
      hlet' (j + 1) hj t htm]
  rw [hf, hf] at hfi
  revert hfi
  cases v i <;> cases v (i + m) <;> decide


/-! ## Words made of blocks -/

/-- The weighted numerator `Hsum [c₀, …, c_{k-1}] = Σ_j A^(k-1-j) D^j c_j`, by recursion. -/
def Hsum (A D : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => A ^ xs.length * x + D * Hsum A D xs

theorem Hsum_map_range (A D : ℤ) (f : ℕ → ℤ) (k : ℕ) :
    Hsum A D ((List.range k).map f) = ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j * f j := by
  induction k generalizing f with
  | zero => simp [Hsum]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Hsum, List.length_map,
      List.length_range, ih, sum_succ]
    rfl

theorem ofFn_eq_map_range {α : Type} (g : ℕ → α) :
    ∀ n, List.ofFn (fun i : Fin n => g i.val) = (List.range n).map g := by
  intro n
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    exact ih (fun i => g (i + 1))

/-- Slope, denominator and intercept of a concatenation of blocks with a common slope and
denominator. -/
theorem flatten_data (A₀ D₀ : ℤ) :
    ∀ L : List (List Bool), (∀ x ∈ L, cA x = A₀ ∧ cD x = D₀) →
      cA L.flatten = A₀ ^ L.length ∧ cD L.flatten = D₀ ^ L.length ∧
        cB L.flatten = Hsum A₀ D₀ (L.map cB) := by
  intro L
  induction L with
  | nil => intro _; simp [cA, cD, cB, Hsum]
  | cons x L ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨hx1, hx2⟩ := h x List.mem_cons_self
    refine ⟨?_, ?_, ?_⟩
    · rw [List.flatten_cons, cA_append, h1, hx1, List.length_cons, pow_succ']
    · rw [List.flatten_cons, cD_append, h2, hx2, List.length_cons, pow_succ']
    · rw [List.flatten_cons, cB_append, h1, h3, hx2, List.map_cons, Hsum, List.length_map]

/-- `2^K F_w(0)` is the integer intercept `B_w` when `D_w = 2^K`. -/
theorem num_intercept (w : List Bool) (K : ℕ) (hk : ke w = K) :
    ((2 : ℚ) ^ K * wordMap w 0).num = cB w := by
  have hD : (cD w : ℚ) = 2 ^ K := by rw [cD_eq, hk]; push_cast; rfl
  have hD0 : ((2 : ℚ) ^ K) ≠ 0 := by positivity
  rw [wordMap_eq, hD, mul_zero, zero_add, mul_div_cancel₀ _ hD0]
  exact Rat.num_intCast _

/-! ## Main theorem -/

/-- **Aligned two-block words.** Let `X`, `Y` have the same letter counts, slope `A = 3^p` and
denominator `D = 2^K` with `A < D`, and intercepts `B_X`, `B_Y`. If the word obtained from a mask
`v` of length `q m` (`true ↦ Y`, `false ↦ X`) has an integer fixed point and
`gcd(Φ, B_Y - B_X) < D - A` with `Φ = Σ_{j<q} A^((q-1-j) m) D^(j m)`, then `v` has period `m`. -/
theorem aligned_blocks_period (X Y : List Bool)
    (hF : X.count false = Y.count false) (hT : X.count true = Y.count true)
    (hstrict : 3 ^ (7 * X.count false + 10 * X.count true) <
      2 ^ (11 * X.count false + 16 * X.count true))
    (q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (v : ℕ → Bool)
    (hsmall : (Int.gcd (∑ j ∈ Finset.range q,
        ((3 : ℤ) ^ (7 * X.count false + 10 * X.count true)) ^ ((q - 1 - j) * m) *
          ((2 : ℤ) ^ (11 * X.count false + 16 * X.count true)) ^ (j * m))
        ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
          (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num) : ℤ) <
      (2 : ℤ) ^ (11 * X.count false + 16 * X.count true) -
        (3 : ℤ) ^ (7 * X.count false + 10 * X.count true))
    (hfix : ∃ z : ℤ, wordMap (List.ofFn (fun i : Fin (q * m) => if v i.val then Y else X)).flatten
      (z : ℚ) = z) :
    ∀ i, i + m < q * m → v i = v (i + m) := by
  obtain ⟨p, hp⟩ : ∃ p, 7 * X.count false + 10 * X.count true = p := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, 11 * X.count false + 16 * X.count true = K := ⟨_, rfl⟩
  have hpX : pe X = p := by rw [pe_eq_count, hp]
  have hpY : pe Y = p := by rw [pe_eq_count, ← hF, ← hT, hp]
  have hkX : ke X = K := by rw [ke_eq_count, hK]
  have hkY : ke Y = K := by rw [ke_eq_count, ← hF, ← hT, hK]
  have hKY : 11 * Y.count false + 16 * Y.count true = K := by rw [← hF, ← hT, hK]
  rw [hp, hK] at hstrict
  rw [hp, hK, hKY, num_intercept X K hkX, num_intercept Y K hkY] at hsmall
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℤ, A₀ = 3 ^ p := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℤ, D₀ = 2 ^ K := ⟨_, rfl⟩
  rw [← hA₀, ← hD₀] at hsmall
  have hAX : cA X = A₀ := by rw [cA_eq, hpX, hA₀]
  have hAY : cA Y = A₀ := by rw [cA_eq, hpY, hA₀]
  have hDX : cD X = D₀ := by rw [cD_eq, hkX, hD₀]
  have hDY : cD Y = D₀ := by rw [cD_eq, hkY, hD₀]
  have hApos : 0 < A₀ := by rw [hA₀]; positivity
  have hAD : A₀ < D₀ := by rw [hA₀, hD₀]; exact_mod_cast hstrict
  have hcop : IsCoprime A₀ D₀ := by
    rw [hA₀, hD₀]
    exact (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow
  -- the expanded word
  obtain ⟨blk, hblk⟩ : ∃ blk : ℕ → List Bool, ∀ i, blk i = if v i then Y else X :=
    ⟨_, fun _ => rfl⟩
  rw [show (fun i : Fin (q * m) => if v i.val then Y else X) = (fun i : Fin (q * m) => blk i.val)
    from funext fun i => (hblk i).symm, ofFn_eq_map_range blk (q * m),
    exists_int_fixed_iff] at hfix
  have hL : ∀ x ∈ (List.range (q * m)).map blk, cA x = A₀ ∧ cD x = D₀ := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [hblk]
    split_ifs
    · exact ⟨hAY, hDY⟩
    · exact ⟨hAX, hDX⟩
  obtain ⟨h1, h2, h3⟩ := flatten_data A₀ D₀ _ hL
  unfold Closes at hfix
  rw [h1, h2, h3, List.length_map, List.length_range, List.map_map, Hsum_map_range] at hfix
  -- `B = B_X S + c T`
  obtain ⟨Sk, hSk⟩ : ∃ Sk : ℤ, Sk = ∑ i ∈ Finset.range (q * m), A₀ ^ (q * m - 1 - i) * D₀ ^ i :=
    ⟨_, rfl⟩
  have hBsplit : ∑ i ∈ Finset.range (q * m), A₀ ^ (q * m - 1 - i) * D₀ ^ i * (cB ∘ blk) i =
      cB X * Sk + (cB Y - cB X) *
        ∑ i ∈ Finset.range (q * m), (if v i then A₀ ^ (q * m - 1 - i) * D₀ ^ i else 0) := by
    rw [hSk, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, hblk]
    split_ifs <;> ring
  have hgeomk : D₀ ^ (q * m) - A₀ ^ (q * m) = (D₀ - A₀) * Sk := by rw [hSk, geom]
  rw [hBsplit, hgeomk] at hfix
  have hST : Sk ∣ (cB Y - cB X) *
      ∑ i ∈ Finset.range (q * m), (if v i then A₀ ^ (q * m - 1 - i) * D₀ ^ i else 0) :=
    (dvd_add_right (dvd_mul_left Sk (cB X))).mp ((dvd_mul_left _ _).trans hfix)
  -- `Φ ∣ S_k`
  have hΦS : (∑ j ∈ Finset.range q, A₀ ^ ((q - 1 - j) * m) * D₀ ^ (j * m)) ∣ Sk := by
    have hb := block_sum A₀ D₀ m q (fun _ => 1)
    simp only [mul_one] at hb
    rw [hSk, hb, ← Finset.sum_mul]
    apply dvd_mul_of_dvd_left
    apply dvd_of_eq
    apply Finset.sum_congr rfl
    intro j _
    rw [← pow_mul, ← pow_mul, mul_comm m, mul_comm m]
  exact block_period_of_dvd A₀ D₀ (cB Y - cB X) q m v hApos hAD hcop hq hm
    hsmall (hΦS.trans hST)

/-- The gcd hypothesis holds for `X = [false, true]`, `Y = [true, false]`, `q = 2`, `m = 1`:
`Φ = A + D = 3^17 + 2^27`, `B_Y - B_X = 1935360`, `gcd(Φ, 1935360) = 1 < D - A`. -/
theorem aligned_blocks_example :
    (Int.gcd (∑ j ∈ Finset.range 2,
        ((3 : ℤ) ^ (7 * [false, true].count false + 10 * [false, true].count true)) ^
          ((2 - 1 - j) * 1) *
        ((2 : ℤ) ^ (11 * [false, true].count false + 16 * [false, true].count true)) ^ (j * 1))
      ((((2 : ℚ) ^ (11 * [true, false].count false + 16 * [true, false].count true)) *
          wordMap [true, false] 0).num -
        (((2 : ℚ) ^ (11 * [false, true].count false + 16 * [false, true].count true)) *
          wordMap [false, true] 0).num) : ℤ) <
      (2 : ℤ) ^ (11 * [false, true].count false + 16 * [false, true].count true) -
        (3 : ℤ) ^ (7 * [false, true].count false + 10 * [false, true].count true) := by
  have cF : [false, true].count false = 1 := by decide
  have cT : [false, true].count true = 1 := by decide
  have dF : [true, false].count false = 1 := by decide
  have dT : [true, false].count true = 1 := by decide
  rw [cF, cT, dF, dT, num_intercept [true, false] 27 (by decide),
    num_intercept [false, true] 27 (by decide)]
  norm_num [cB, cA, slope, icpt, denom, Finset.sum_range_succ]

/-- A genuine exclusion obtained from the theorem: for `X = [false, true]`, `Y = [true, false]`
the word `X Y` (mask `01`, which has no period `1`) has no integer fixed point. -/
theorem aligned_blocks_exclusion_example :
    ¬ ∃ z : ℤ, wordMap (List.ofFn (fun i : Fin (2 * 1) =>
      if (fun i => decide (i = 1) : ℕ → Bool) i.val then [true, false] else [false, true])).flatten
      (z : ℚ) = z := by
  intro hfix
  have h := aligned_blocks_period [false, true] [true, false] (by decide) (by decide)
    (by norm_num) 2 1 (le_refl 2) one_pos (fun i => decide (i = 1)) aligned_blocks_example hfix 0
    (by norm_num)
  exact absurd h (by decide)

end FrozenGapPrimePowerCollatz

open BalancedFrozenGap in
theorem solution (X Y : List Bool)
    (hF : X.count false = Y.count false) (hT : X.count true = Y.count true)
    (hstrict : 3 ^ (7 * X.count false + 10 * X.count true) <
      2 ^ (11 * X.count false + 16 * X.count true))
    (q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (v : ℕ → Bool)
    (hsmall : (Int.gcd (∑ j ∈ Finset.range q,
        ((3 : ℤ) ^ (7 * X.count false + 10 * X.count true)) ^ ((q - 1 - j) * m) *
          ((2 : ℤ) ^ (11 * X.count false + 16 * X.count true)) ^ (j * m))
        ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
          (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num) : ℤ) <
      (2 : ℤ) ^ (11 * X.count false + 16 * X.count true) -
        (3 : ℤ) ^ (7 * X.count false + 10 * X.count true))
    (hfix : ∃ z : ℤ, wordMap (List.ofFn (fun i : Fin (q * m) => if v i.val then Y else X)).flatten
      (z : ℚ) = z) :
    ∀ i, i + m < q * m → v i = v (i + m) :=
  FrozenGapPrimePowerCollatz.aligned_blocks_period X Y hF hT hstrict q m hq hm v hsmall hfix
