-- Prove2me | solution 1 for FrozenGapBlockSwap.block_swap_no_integer_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T00:41:35.778216+00:00
-- url     : https://prove2.me/submissions/5f42fe7a-4abe-447b-91e9-a87252799f72

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# Balanced arrangements of two one-swap blocks have no integral fixed point

Consider the two affine maps on `ℚ`
* `F₁ x = (2187 x + 189) / 2048`   (`2187 = 3^7`, `2048 = 2^11`),
* `F₂ x = (59049 x + 5103) / 65536` (`59049 = 3^10`, `65536 = 2^16`).

A word over `{1, 2}` is a `List Bool` (`false` = letter 1, `true` = letter 2), and `wordMap w`
applies the letters of `w` from left to right. For arbitrary words `P`, `S` put
`X = P ++ [false, true] ++ S` and `Y = P ++ [true, false] ++ S`: two blocks with the same letter
counts that differ by one internal adjacent interchange `12 ↔ 21`. The blocks are arranged along
a mechanical word `mech a n r` (`true` ↦ `Y`, `false` ↦ `X`).

Main result (`block_swap_no_integer_fixed_point`): if `0 < a < n` (both blocks occur), the
composite map of `(mech a n r).flatMap (fun b => if b then Y else X)` has no integer fixed point.
The expanded word need not be balanced.

Proof outline. Write the composite of a word as `x ↦ (A x + B) / D`; an integer fixed point means
`D - A ∣ B` ("closing").
1. Closing is invariant under rotation, since slopes and denominators of words are coprime to
   `D - A`. Rotating the block arrangement by one block is a rotation of the expanded word.
2. If `gcd(a, n) = g > 1`, the arrangement is a `g`-th power, and closing of a power implies
   closing of its root.
3. For coprime `a, n` the phases `r = 0` and `r = 1` are rotations of the given arrangement and
   differ by replacing one adjacent pair `X Y` by `Y X`. Because `X` and `Y` have the same slope
   `A₀` and denominator `D₀`, the two intercepts differ by `(D₀ - A₀) · 35 · 2^k · 3^l`.
4. With `N ≥ 2` blocks the full defect is `D₀^N - A₀^N = (D₀ - A₀) G` with `G ≥ D₀ > 35`, so it
   cannot divide `35 (D₀ - A₀)`.

The rotation and adjacent-interchange cancellation method for balanced itineraries follows
K. Knight, "Collatz high cycles do not exist", Discrete Mathematics (2026), and the rotated
numerator cancellation recorded by Mahler (rStation 4, v1).
-/


namespace FrozenGapBlockSwap

open BalancedFrozenGap

/-! ## Mechanical letters -/

/-- The `i`-th letter of the mechanical word of slope `a / n` and intercept `r`
(`true` = letter `2`). -/
def mechLetter (a n r i : ℕ) : Bool :=
  decide (((i + 1) * a + r) / n - (i * a + r) / n = 1)

/-- Mechanical letters read for `L` positions (used for powers). -/
def mechL (L a n r : ℕ) : List Bool :=
  (List.range L).map (mechLetter a n r)

theorem mech_eq_mechL (a n r : ℕ) : mech a n r = mechL n a n r := rfl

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

/-! ## The adjacent interchange -/

/-- The commutator of the two letters in a common context. -/
theorem cB_swap (P S : List Bool) :
    cB (P ++ [false, true] ++ S) - cB (P ++ [true, false] ++ S) =
      -(1935360 * (cD P * cA S)) := by
  simp only [cB_append, cD_append, cA, cB, cD, slope, icpt, denom]
  norm_num
  ring

theorem delta_swap (P S : List Bool) :
    cD (P ++ [true, false] ++ S) - cA (P ++ [true, false] ++ S) =
      cD (P ++ [false, true] ++ S) - cA (P ++ [false, true] ++ S) := by
  simp only [cA_append, cD_append, cA, cD, slope, denom]
  norm_num

/-! ## Mechanical words -/

theorem mechLetter_shift (a n r i : ℕ) : mechLetter a n (r + a) i = mechLetter a n r (i + 1) := by
  unfold mechLetter
  have h1 : (i + 1) * a + (r + a) = (i + 1 + 1) * a + r := by ring
  have h2 : i * a + (r + a) = (i + 1) * a + r := by ring
  rw [h1, h2]

theorem mechLetter_wrap (a m r : ℕ) : mechLetter a (m + 1) (r + a) m = mechLetter a (m + 1) r 0 := by
  unfold mechLetter
  have h1 : (m + 1) * a + (r + a) = (a + r) + (m + 1) * a := by ring
  have h2 : m * a + (r + a) = r + (m + 1) * a := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.add_mul_div_left _ _ (Nat.succ_pos m),
    Nat.add_sub_add_right]
  simp [add_comm]

theorem mechLetter_period (a n r i : ℕ) (hn : 0 < n) :
    mechLetter a n (r + n) i = mechLetter a n r i := by
  unfold mechLetter
  have h1 : (i + 1) * a + (r + n) = ((i + 1) * a + r) + n * 1 := by ring
  have h2 : i * a + (r + n) = (i * a + r) + n * 1 := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn, Nat.add_sub_add_right]

theorem mechLetter_add_period (a n r i : ℕ) (hn : 0 < n) :
    mechLetter a n r (n + i) = mechLetter a n r i := by
  unfold mechLetter
  have h1 : (n + i + 1) * a + r = ((i + 1) * a + r) + n * a := by ring
  have h2 : (n + i) * a + r = (i * a + r) + n * a := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn, Nat.add_sub_add_right]

theorem mechLetter_scale (a n r g i : ℕ) (hg : 0 < g) :
    mechLetter (g * a) (g * n) r i = mechLetter a n (r / g) i := by
  unfold mechLetter
  have h1 : (i + 1) * (g * a) + r = g * ((i + 1) * a) + r := by ring
  have h2 : i * (g * a) + r = g * (i * a) + r := by ring
  rw [h1, h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hg,
    Nat.mul_add_div hg]

/-- Shifting the intercept by `a` rotates the word by one letter. -/
theorem mechL_rotate (a n r : ℕ) (hn : 0 < n) :
    ∃ x T, mechL n a n r = x :: T ∧ mechL n a n (r + a) = T ++ [x] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨mechLetter a (m + 1) r 0, (List.range m).map fun i => mechLetter a (m + 1) r (i + 1),
    ?_, ?_⟩
  · simp [mechL, List.range_succ_eq_map, List.map_map, Function.comp_def]
  · rw [mechL, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, mechLetter_wrap]
    congr 1
    apply List.map_congr_left
    intro i _
    exact mechLetter_shift a (m + 1) r i

theorem mechL_mod (L a n r : ℕ) (hn : 0 < n) : mechL L a n r = mechL L a n (r % n) := by
  have : ∀ q s, mechL L a n (s + q * n) = mechL L a n s := by
    intro q s
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← ih, show s + (q + 1) * n = (s + q * n) + n by ring]
      unfold mechL
      congr 1
      funext i
      exact mechLetter_period a n _ i hn
  conv_lhs => rw [← Nat.mod_add_div r n, mul_comm, this]

/-- For coprime `a, n` with `2 ≤ n` there is exactly one `i ≤ n` with `n ∣ i a + 1`,
and it satisfies `1 ≤ i ≤ n - 1`. -/
theorem exists_unique_index (a n : ℕ) (hn : 2 ≤ n) (hcop : Nat.Coprime a n) :
    ∃ j, j + 2 ≤ n ∧ n ∣ (j + 1) * a + 1 ∧ ∀ k, k ≤ n → n ∣ k * a + 1 → k = j + 1 := by
  haveI : NeZero n := ⟨by omega⟩
  set u := ZMod.unitOfCoprime a hcop
  have hu : ((u : (ZMod n)ˣ) : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a hcop
  set i := ((-1 : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)).val
  have hi : i < n := ZMod.val_lt _
  have hdvd : n ∣ i * a + 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod n) n]
    push_cast
    rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul]
    ring
  have hn1 : ¬ n ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact hn1 (by simpa using hdvd)
  refine ⟨i - 1, by omega, by rwa [show i - 1 + 1 = i by omega], ?_⟩
  intro k hk hkd
  rw [show i - 1 + 1 = i by omega]
  have hkn : k < n := by
    rcases Nat.lt_or_ge k n with h | h
    · exact h
    · exfalso
      have hk' : k = n := by omega
      rw [hk'] at hkd
      exact hn1 ((Nat.dvd_add_right (dvd_mul_right n a)).mp hkd)
  have hz : ((k * a + 1 : ℕ) : ZMod n) = 0 := (CharP.cast_eq_zero_iff (ZMod n) n _).mpr hkd
  push_cast at hz
  have hkz : (k : ZMod n) = (i : ZMod n) := by
    rw [ZMod.natCast_zmod_val]
    have : (k : ZMod n) * (u : ZMod n) = -1 := by rw [hu]; linear_combination hz
    calc (k : ZMod n) = (k : ZMod n) * (u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = -1 * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := by rw [this]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hkn, Nat.mod_eq_of_lt hi] at hkz
  exact hkz

theorem div_step (a n x : ℕ) (hn : 0 < n) (ha : a ≤ n) :
    x / n ≤ (x + a) / n ∧ (x + a) / n ≤ x / n + 1 := by
  refine ⟨Nat.div_le_div_right (by omega), ?_⟩
  calc (x + a) / n ≤ (x + n) / n := Nat.div_le_div_right (by omega)
    _ = x / n + 1 := Nat.add_div_right x hn

theorem mechLetter_one_eq (a n k : ℕ) (h1 : ¬ n ∣ k * a + 1) (h2 : ¬ n ∣ (k + 1) * a + 1) :
    mechLetter a n 1 k = mechLetter a n 0 k := by
  unfold mechLetter
  have e1 : (k * a + 1) / n = k * a / n + if n ∣ k * a + 1 then 1 else 0 := Nat.succ_div
  have e2 : ((k + 1) * a + 1) / n = (k + 1) * a / n + if n ∣ (k + 1) * a + 1 then 1 else 0 :=
    Nat.succ_div
  rw [e1, e2, if_neg h1, if_neg h2]
  simp

theorem mechLetter_at_left (a n j : ℕ) (hn : 0 < n) (ha : a ≤ n) (h1 : ¬ n ∣ j * a + 1)
    (h2 : n ∣ (j + 1) * a + 1) :
    mechLetter a n 0 j = false ∧ mechLetter a n 1 j = true := by
  unfold mechLetter
  have e1 : (j * a + 1) / n = j * a / n + if n ∣ j * a + 1 then 1 else 0 := Nat.succ_div
  have e2 : ((j + 1) * a + 1) / n = (j + 1) * a / n + if n ∣ (j + 1) * a + 1 then 1 else 0 :=
    Nat.succ_div
  rw [if_neg h1] at e1
  rw [if_pos h2] at e2
  have hs : (j + 1) * a = j * a + a := by ring
  rw [hs] at e2 ⊢
  have b0 := div_step a n (j * a) hn ha
  have b1 := div_step a n (j * a + 1) hn ha
  rw [show j * a + 1 + a = j * a + a + 1 by ring] at b1
  simp only [add_zero, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem mechLetter_at_right (a n j : ℕ) (hn : 0 < n) (ha : a ≤ n) (h1 : n ∣ (j + 1) * a + 1)
    (h2 : ¬ n ∣ (j + 1 + 1) * a + 1) :
    mechLetter a n 0 (j + 1) = true ∧ mechLetter a n 1 (j + 1) = false := by
  unfold mechLetter
  have e1 : ((j + 1) * a + 1) / n = (j + 1) * a / n + if n ∣ (j + 1) * a + 1 then 1 else 0 :=
    Nat.succ_div
  have e2 : ((j + 1 + 1) * a + 1) / n =
      (j + 1 + 1) * a / n + if n ∣ (j + 1 + 1) * a + 1 then 1 else 0 := Nat.succ_div
  rw [if_pos h1] at e1
  rw [if_neg h2] at e2
  have hs : (j + 1 + 1) * a = (j + 1) * a + a := by ring
  rw [hs] at e2 ⊢
  have b0 := div_step a n ((j + 1) * a) hn ha
  have b1 := div_step a n ((j + 1) * a + 1) hn ha
  rw [show (j + 1) * a + 1 + a = (j + 1) * a + a + 1 by ring] at b1
  simp only [add_zero, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem map_range_split (f : ℕ → Bool) (j m : ℕ) :
    (List.range (j + 2 + m)).map f =
      (List.range j).map f ++ [f j, f (j + 1)] ++ (List.range m).map (fun i => f (j + 2 + i)) := by
  rw [List.range_add, List.range_add]
  simp [List.range_succ, List.map_map, Function.comp_def]

theorem mechL_block (L a n r : ℕ) (hn : 0 < n) :
    mechL (n + L) a n r = mechL n a n r ++ mechL L a n r := by
  unfold mechL
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  congr 1
  funext i
  exact mechLetter_add_period a n r i hn

theorem mechL_ne_nil (L a n r : ℕ) (hL : 0 < L) : mechL L a n r ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [mechL] at this
  omega


/-! ## Rotating block arrangements -/

theorem closes_shift_blk (blk : Bool → List Bool) (a n r : ℕ) (hn : 0 < n)
    (h : Closes ((mechL n a n r).flatMap blk)) : Closes ((mechL n a n (r + a)).flatMap blk) := by
  obtain ⟨x, T, h1, h2⟩ := mechL_rotate a n r hn
  rw [h1, List.flatMap_cons] at h
  rw [h2, List.flatMap_append]
  have e : [x].flatMap blk = blk x := by simp
  rw [e]
  exact closes_comm h

theorem closes_shift_mul_blk (blk : Bool → List Bool) (a n r : ℕ) (hn : 0 < n)
    (h : Closes ((mechL n a n r).flatMap blk)) (k : ℕ) :
    Closes ((mechL n a n (r + k * a)).flatMap blk) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := closes_shift_blk blk a n (r + k * a) hn ih
    rwa [show r + k * a + a = r + (k + 1) * a by ring] at this

/-- For coprime `a, n`, closing of one phase of an arrangement gives closing of every phase. -/
theorem closes_phase_blk (blk : Bool → List Bool) (a n r j : ℕ) (hn : 0 < n)
    (hcop : Nat.Coprime a n) (h : Closes ((mechL n a n r).flatMap blk)) :
    Closes ((mechL n a n j).flatMap blk) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  set u := ZMod.unitOfCoprime a hcop
  have hu : ((u : (ZMod n)ˣ) : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a hcop
  set k := (((j : ZMod n) - r) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)).val
  have hk : (r + k * a) % n = j % n := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]
    ring
  have := closes_shift_mul_blk blk a n r hn h k
  rwa [mechL_mod _ _ _ _ hn, hk, ← mechL_mod _ _ _ _ hn] at this

/-! ## Powers -/

/-- If `W (k + 1) = T ++ W k` and `W 0 = []`, closing of `W g` (nonempty) implies closing of `T`. -/
theorem closes_of_rep (T : List Bool) (W : ℕ → List Bool) (h0 : W 0 = [])
    (hs : ∀ k, W (k + 1) = T ++ W k) (g : ℕ) (hW : W g ≠ []) (h : Closes (W g)) : Closes T := by
  have inv : ∀ k, cB (W k) * (cD T - cA T) = cB T * (cD (W k) - cA (W k)) := by
    intro k
    induction k with
    | zero => simp [h0, cB, cA, cD]
    | succ k ih =>
      rw [hs, cB_append, cA_append, cD_append]
      linear_combination (cD T) * ih
  have hΔ := delta_ne_zero hW
  obtain ⟨y, hy⟩ := h
  refine ⟨y, mul_left_cancel₀ hΔ ?_⟩
  linear_combination (-1 : ℤ) * inv g + (cD T - cA T) * hy

/-! ## The block interchange -/

/-- The block attached to a letter of the arrangement: `true ↦ Y`, `false ↦ X`. -/
def blockOf (P S : List Bool) (b : Bool) : List Bool :=
  if b then P ++ [true, false] ++ S else P ++ [false, true] ++ S

theorem cA_blockOf (P S : List Bool) (b : Bool) :
    cA (blockOf P S b) = cA (P ++ [false, true] ++ S) := by
  cases b
  · rfl
  · simp only [blockOf, if_true, cA_append, cA, slope]
    norm_num

theorem cD_blockOf (P S : List Bool) (b : Bool) :
    cD (blockOf P S b) = cD (P ++ [false, true] ++ S) := by
  cases b
  · rfl
  · simp only [blockOf, if_true, cD_append, cD, denom]
    norm_num

theorem cA_flatMap_blockOf (P S l : List Bool) :
    cA (l.flatMap (blockOf P S)) = cA (P ++ [false, true] ++ S) ^ l.length := by
  induction l with
  | nil => simp [cA]
  | cons b l ih => rw [List.flatMap_cons, cA_append, ih, cA_blockOf, List.length_cons, pow_succ']

theorem cD_flatMap_blockOf (P S l : List Bool) :
    cD (l.flatMap (blockOf P S)) = cD (P ++ [false, true] ++ S) ^ l.length := by
  induction l with
  | nil => simp [cD]
  | cons b l ih => rw [List.flatMap_cons, cD_append, ih, cD_blockOf, List.length_cons, pow_succ']

theorem flatMap_blockOf_ne_nil (P S l : List Bool) (hl : l ≠ []) :
    l.flatMap (blockOf P S) ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => cases b <;> simp [blockOf]

/-- `D^(m+2) - A^(m+2) = (D - A) G` with `G ≥ D`. -/
theorem geom_factor (D A : ℤ) (hA : 0 ≤ A) (hD : 1 ≤ D) (m : ℕ) :
    ∃ G, D ^ (m + 2) - A ^ (m + 2) = (D - A) * G ∧ D ≤ G := by
  induction m with
  | zero => exact ⟨D + A, by ring, by linarith⟩
  | succ m ih =>
    obtain ⟨G, hG, hle⟩ := ih
    refine ⟨D * G + A ^ (m + 2), by linear_combination D * hG, ?_⟩
    have := pow_nonneg hA (m + 2)
    nlinarith

/-- Two arrangements with `N ≥ 2` blocks, differing by `X Y ↔ Y X`, cannot both close. -/
theorem not_closes_block_swap (P S Q R : List Bool) (m : ℕ)
    (hA : cA (Q ++ (blockOf P S false ++ blockOf P S true) ++ R) =
      cA (P ++ [false, true] ++ S) ^ (m + 2))
    (hD : cD (Q ++ (blockOf P S false ++ blockOf P S true) ++ R) =
      cD (P ++ [false, true] ++ S) ^ (m + 2))
    (h0 : Closes (Q ++ (blockOf P S false ++ blockOf P S true) ++ R))
    (h1 : Closes (Q ++ (blockOf P S true ++ blockOf P S false) ++ R)) : False := by
  set X := P ++ [false, true] ++ S with hX
  set Y := P ++ [true, false] ++ S with hY
  have hXb : blockOf P S false = X := rfl
  have hYb : blockOf P S true = Y := rfl
  rw [hXb, hYb] at hA hD h0
  rw [hXb, hYb] at h1
  have hAXY : cA Y = cA X := by rw [← hYb, cA_blockOf]
  have hDXY : cD Y = cD X := by rw [← hYb, cD_blockOf]
  unfold Closes at h0 h1
  have hΔ : cD (Q ++ (Y ++ X) ++ R) - cA (Q ++ (Y ++ X) ++ R) =
      cD (Q ++ (X ++ Y) ++ R) - cA (Q ++ (X ++ Y) ++ R) := by
    simp only [cA_append, cD_append]; ring
  rw [hΔ] at h1
  have hBXY : cB X - cB Y = -(1935360 * (cD P * cA S)) := cB_swap P S
  have hdiff : cB (Q ++ (X ++ Y) ++ R) - cB (Q ++ (Y ++ X) ++ R) =
      35 * 55296 * (cD P * cA S * cD Q * cA R) * (cD X - cA X) := by
    simp only [cB_append, cA_append, cD_append]
    rw [hAXY, hDXY]
    linear_combination (cA R * cD Q * (cA X - cD X)) * hBXY
  have hne : Q ++ (X ++ Y) ++ R ≠ [] := by simp [hX]
  have hd : cD (Q ++ (X ++ Y) ++ R) - cA (Q ++ (X ++ Y) ++ R) ∣
      35 * 55296 * (cD P * cA S * cD Q * cA R) * (cD X - cA X) := by
    rw [← hdiff]; exact dvd_sub h0 h1
  have c2 := fun k => (delta_coprime hne k).1
  have c3 := fun k => (delta_coprime hne k).2
  have hunit : IsCoprime (cD (Q ++ (X ++ Y) ++ R) - cA (Q ++ (X ++ Y) ++ R))
      (55296 * (cD P * cA S * cD Q * cA R)) := by
    rw [cD_eq P, cA_eq S, cD_eq Q, cA_eq R, show (55296 : ℤ) = 2 ^ 11 * 3 ^ 3 by norm_num]
    exact ((c2 11).mul_right (c3 3)).mul_right
      ((((c2 _).mul_right (c3 _)).mul_right (c2 _)).mul_right (c3 _))
  have hd35 : cD (Q ++ (X ++ Y) ++ R) - cA (Q ++ (X ++ Y) ++ R) ∣ 35 * (cD X - cA X) := by
    apply hunit.dvd_of_dvd_mul_left
    have e : 35 * 55296 * (cD P * cA S * cD Q * cA R) * (cD X - cA X) =
        55296 * (cD P * cA S * cD Q * cA R) * (35 * (cD X - cA X)) := by ring
    rw [← e]; exact hd
  rw [hA, hD] at hd35
  have hXne : X ≠ [] := by simp [hX]
  have hA0 : 0 ≤ cA X := by rw [cA_eq]; positivity
  have hD1 : 2048 ≤ cD X := by
    rw [cD_eq]
    have : (2 : ℕ) ^ 11 ≤ 2 ^ ke X := Nat.pow_le_pow_right (by norm_num) (ke_ge hXne)
    exact_mod_cast this
  obtain ⟨G, hG, hGle⟩ := geom_factor (cD X) (cA X) hA0 (by linarith) m
  rw [hG, mul_comm 35] at hd35
  have hG35 : G ∣ 35 := (mul_dvd_mul_iff_left (delta_ne_zero hXne)).mp hd35
  have := Int.le_of_dvd (by norm_num) hG35
  linarith

theorem flatMap_split (f : Bool → List Bool) (Pm Sm : List Bool) (b c : Bool) :
    (Pm ++ [b, c] ++ Sm).flatMap f = Pm.flatMap f ++ (f b ++ f c) ++ Sm.flatMap f := by
  simp [List.flatMap_append]

/-- A primitive arrangement of the two blocks does not close. -/
theorem not_closes_block_primitive (P S : List Bool) (a n r : ℕ) (hn : 2 ≤ n) (ha : a ≤ n)
    (hcop : Nat.Coprime a n) : ¬ Closes ((mechL n a n r).flatMap (blockOf P S)) := by
  intro h
  have h0 := closes_phase_blk (blockOf P S) a n r 0 (by omega) hcop h
  have h1 := closes_phase_blk (blockOf P S) a n r 1 (by omega) hcop h
  have hA := cA_flatMap_blockOf P S (mechL n a n 0)
  have hD := cD_flatMap_blockOf P S (mechL n a n 0)
  have hlen : (mechL n a n 0).length = n := by simp [mechL]
  rw [hlen] at hA hD
  obtain ⟨j, hj, hjd, huniq⟩ := exists_unique_index a n hn hcop
  have hnd : ∀ k, k ≤ n → k ≠ j + 1 → ¬ n ∣ k * a + 1 := fun k hk hne hd => hne (huniq k hk hd)
  obtain ⟨m, rfl⟩ : ∃ m, n = j + 2 + m := ⟨n - (j + 2), by omega⟩
  have hpos : 0 < j + 2 + m := by omega
  obtain ⟨hl0, hl1⟩ := mechLetter_at_left a _ j hpos ha (hnd j (by omega) (by omega)) hjd
  obtain ⟨hr0, hr1⟩ := mechLetter_at_right a _ j hpos ha hjd (hnd (j + 1 + 1) (by omega) (by omega))
  set Pm := (List.range j).map (mechLetter a (j + 2 + m) 0)
  set Sm := (List.range m).map (fun i => mechLetter a (j + 2 + m) 0 (j + 2 + i))
  have w0 : mechL (j + 2 + m) a (j + 2 + m) 0 = Pm ++ [false, true] ++ Sm := by
    rw [mechL, map_range_split, hl0, hr0]
  have w1 : mechL (j + 2 + m) a (j + 2 + m) 1 = Pm ++ [true, false] ++ Sm := by
    have hP : (List.range j).map (mechLetter a (j + 2 + m) 1) = Pm := by
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      exact mechLetter_one_eq a _ k (hnd k (by omega) (by omega)) (hnd (k + 1) (by omega) (by omega))
    have hS : (List.range m).map (fun i => mechLetter a (j + 2 + m) 1 (j + 2 + i)) = Sm := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      exact mechLetter_one_eq a _ _ (hnd _ (by omega) (by omega))
        (hnd (j + 2 + i + 1) (by omega) (by omega))
    rw [mechL, map_range_split, hl1, hr1, hP, hS]
  rw [w0, flatMap_split] at h0 hA hD
  rw [w1, flatMap_split] at h1
  rw [show j + 2 + m = (j + m) + 2 by omega] at hA hD
  exact not_closes_block_swap P S _ _ (j + m) hA hD h0 h1

/-- No arrangement of the two blocks along a mechanical word with both blocks present closes. -/
theorem not_closes_block (P S : List Bool) (n a r : ℕ) (ha0 : 0 < a) (han : a < n) :
    ¬ Closes ((mech a n r).flatMap (blockOf P S)) := by
  intro h
  have hn : 0 < n := by omega
  rw [mech_eq_mechL] at h
  have hg := Nat.gcd_pos_of_pos_right a hn
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hda := Nat.gcd_dvd_left a n
  have hdn := Nat.gcd_dvd_right a n
  generalize Nat.gcd a n = g at hg hc hda hdn
  obtain ⟨a', rfl⟩ := hda
  obtain ⟨n', rfl⟩ := hdn
  rw [Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg] at hc
  have hn' : 0 < n' := Nat.pos_of_mul_pos_left hn
  have ha' : a' < n' := Nat.lt_of_mul_lt_mul_left han
  have ha'0 : 0 < a' := Nat.pos_of_mul_pos_left ha0
  have hw : mechL (g * n') (g * a') (g * n') r = mechL (g * n') a' n' (r / g) := by
    unfold mechL
    congr 1
    funext i
    exact mechLetter_scale a' n' r g i hg
  rw [hw] at h
  have ht := closes_of_rep ((mechL n' a' n' (r / g)).flatMap (blockOf P S))
    (fun k => (mechL (k * n') a' n' (r / g)).flatMap (blockOf P S)) (by simp [mechL])
    (fun k => by
      try simp only
      rw [show (k + 1) * n' = n' + k * n' by ring, mechL_block _ _ _ _ hn', List.flatMap_append])
    g (flatMap_blockOf_ne_nil P S _ (mechL_ne_nil _ _ _ _ (Nat.mul_pos hg hn'))) h
  exact not_closes_block_primitive P S a' n' (r / g) (by omega) ha'.le hc ht

/-- **Main theorem.** Let `X = P ++ [false, true] ++ S` and `Y = P ++ [true, false] ++ S`.
For `0 < a < n` and any intercept `r`, the word obtained from the mechanical word `mech a n r`
by replacing each letter `2` with `Y` and each letter `1` with `X` gives a composite of the
frozen-gap maps with no integer fixed point. -/
theorem block_swap_no_integer_fixed_point (P S : List Bool) (n a r : ℕ) (ha0 : 0 < a)
    (han : a < n) :
    ¬ ∃ x : ℤ, wordMap ((mech a n r).flatMap
      (fun b => if b then P ++ [true, false] ++ S else P ++ [false, true] ++ S)) (x : ℚ) = x := by
  rw [exists_int_fixed_iff]
  exact not_closes_block P S n a r ha0 han

/-- An example of the block construction: `P = [true]`, `S = []`, `mech 1 2 0 = [false, true]`. -/
theorem block_example :
    (mech 1 2 0).flatMap (fun b => if b then [true] ++ [true, false] ++ [] else
      [true] ++ [false, true] ++ []) = [true, false, true, true, true, false] := by decide

end FrozenGapBlockSwap

open BalancedFrozenGap in
theorem solution (P S : List Bool) (n a r : ℕ) (ha0 : 0 < a) (han : a < n) :
    ¬ ∃ x : ℤ, wordMap ((mech a n r).flatMap
      (fun b => if b then P ++ [true, false] ++ S else P ++ [false, true] ++ S)) (x : ℚ) = x :=
  FrozenGapBlockSwap.block_swap_no_integer_fixed_point P S n a r ha0 han
