-- Prove2me | solution 1 for FrozenGapMechSwap.mech_one_adjacent_swap_no_integer_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T02:23:19.743471+00:00
-- url     : https://prove2.me/submissions/255087eb-035f-447f-a75f-c0b5d8e54b1e

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# One adjacent swap in a proper power of a mechanical word

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), let
`w = mech (g a) (g n) r` with `g ≥ 2` and `0 < a < n`; it is `n`-periodic, a `g`-th power.
Main result (`mech_one_adjacent_swap_no_integer_fixed_point`): interchanging two unlike adjacent
letters of `w` at positions `i`, `i + 1` gives a word whose composite has no integer fixed point.

Proof. Write `i = q n + j` with `j < n`. Rotating the perturbed word left by `j` (rotation
preserves integral closure) gives `g` blocks of length `n`, each equal to `[x, ¬x] ++ S` where
`x`, `¬x` are the two letters at `i`, `i + 1`, except block `q`, which is `[¬x, x] ++ S`.
This is an arrangement of the one-swap blocks `[false, true] ++ S`, `[true, false] ++ S` along a
mask with both letters, so the carry theorem applies: with `A`, `D` the common slope and
denominator, `B = B_X S + c T` with `c = 35 · 2^k 3^l`, `S ∣ 35 T`, and reduction modulo `D`
forces a constant mask.

The adjacent-interchange cancellation goes back to Mahler (rStation 4, v1) and
K. Knight, "Collatz high cycles do not exist", Discrete Mathematics (2026).
-/


namespace FrozenGapMechSwap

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

theorem map_range_split (f : ℕ → Bool) (j m : ℕ) :
    (List.range (j + 2 + m)).map f =
      (List.range j).map f ++ [f j, f (j + 1)] ++ (List.range m).map (fun i => f (j + 2 + i)) := by
  rw [List.range_add, List.range_add]
  simp [List.range_succ, List.map_map, Function.comp_def]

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

/-! ## Mask sums -/

/-- `S v = Σ_j A^(h-1-j) D^j` for a mask `v` of length `h`. -/
def sumS (A D : ℤ) : List Bool → ℤ
  | [] => 0
  | _ :: l => A ^ l.length + D * sumS A D l

/-- `T v = Σ_{j : v_j} A^(h-1-j) D^j`. -/
def sumT (A D : ℤ) : List Bool → ℤ
  | [] => 0
  | true :: l => A ^ l.length + D * sumT A D l
  | false :: l => D * sumT A D l

/-- `F v = Σ_{j : ¬ v_j} A^(h-1-j) D^j`. -/
def sumF (A D : ℤ) : List Bool → ℤ
  | [] => 0
  | true :: l => D * sumF A D l
  | false :: l => A ^ l.length + D * sumF A D l

theorem sumS_eq (A D : ℤ) (v : List Bool) : sumS A D v = sumT A D v + sumF A D v := by
  induction v with
  | nil => rfl
  | cons b l ih => cases b <;> simp only [sumS, sumT, sumF, ih] <;> ring

theorem geom_sumS (A D : ℤ) (v : List Bool) : (D - A) * sumS A D v = D ^ v.length - A ^ v.length := by
  induction v with
  | nil => simp [sumS]
  | cons b l ih =>
    simp only [sumS, List.length_cons]
    linear_combination D * ih

theorem sumT_nonneg {A D : ℤ} (hA : 0 < A) (hD : 0 < D) (v : List Bool) : 0 ≤ sumT A D v := by
  induction v with
  | nil => exact le_refl _
  | cons b l ih =>
    have := pow_pos hA l.length
    cases b <;> simp only [sumT] <;> positivity

theorem sumF_nonneg {A D : ℤ} (hA : 0 < A) (hD : 0 < D) (v : List Bool) : 0 ≤ sumF A D v := by
  induction v with
  | nil => exact le_refl _
  | cons b l ih =>
    have := pow_pos hA l.length
    cases b <;> simp only [sumF] <;> positivity

theorem sumT_pos {A D : ℤ} (hA : 0 < A) (hD : 0 < D) (v : List Bool) (h : true ∈ v) :
    0 < sumT A D v := by
  induction v with
  | nil => simp at h
  | cons b l ih =>
    have h1 := pow_pos hA l.length
    have h2 := sumT_nonneg hA hD l
    cases b
    · have hl : true ∈ l := by simpa using h
      simp only [sumT]
      exact mul_pos hD (ih hl)
    · simp only [sumT]
      positivity

theorem sumF_pos {A D : ℤ} (hA : 0 < A) (hD : 0 < D) (v : List Bool) (h : false ∈ v) :
    0 < sumF A D v := by
  induction v with
  | nil => simp at h
  | cons b l ih =>
    have h1 := pow_pos hA l.length
    have h2 := sumF_nonneg hA hD l
    cases b
    · simp only [sumF]
      positivity
    · have hl : false ∈ l := by simpa using h
      simp only [sumF]
      exact mul_pos hD (ih hl)

/-- The intercept of an arrangement: `B = B_X · S + (B_Y - B_X) · T`. -/
theorem cB_flatMap_blockOf (P S v : List Bool) :
    cB (v.flatMap (blockOf P S)) =
      cB (P ++ [false, true] ++ S) * sumS (cA (P ++ [false, true] ++ S)) (cD (P ++ [false, true] ++ S)) v +
      (cB (P ++ [true, false] ++ S) - cB (P ++ [false, true] ++ S)) *
        sumT (cA (P ++ [false, true] ++ S)) (cD (P ++ [false, true] ++ S)) v := by
  induction v with
  | nil => simp [cB, sumS, sumT]
  | cons b l ih =>
    rw [List.flatMap_cons, cB_append, cA_flatMap_blockOf, cD_blockOf, ih]
    cases b
    · simp only [sumS, sumT, blockOf, Bool.false_eq_true, if_false]
      ring
    · simp only [sumS, sumT, blockOf, if_true]
      ring

/-! ## The carry theorem -/

/-- For every mask `v` containing both letters, the arrangement of the blocks
`X = P ++ [false, true] ++ S` (for `false`) and `Y = P ++ [true, false] ++ S` (for `true`) along
`v` has no integer fixed point. -/
theorem carry_no_integer_fixed_point (P S : List Bool) (v : List Bool) (hT : true ∈ v)
    (hF : false ∈ v) :
    ¬ ∃ x : ℤ, wordMap (v.flatMap
      (fun b => if b then P ++ [true, false] ++ S else P ++ [false, true] ++ S)) (x : ℚ) = x := by
  rw [exists_int_fixed_iff]
  intro hcl
  change Closes (v.flatMap (blockOf P S)) at hcl
  set X := P ++ [false, true] ++ S with hX
  set A := cA X with hAdef
  set D := cD X with hDdef
  have hXne : X ≠ [] := by simp [hX]
  have hA : 0 < A := by rw [hAdef, cA_eq]; positivity
  have hD : 0 < D := by rw [hDdef, cD_eq]; positivity
  have hD35 : 35 < D := by
    rw [hDdef, cD_eq]
    have : (2 : ℕ) ^ 11 ≤ 2 ^ ke X := Nat.pow_le_pow_right (by norm_num) (ke_ge hXne)
    have h' : (2 : ℤ) ^ 11 ≤ 2 ^ ke X := by exact_mod_cast this
    linarith
  have hvne : v ≠ [] := by rintro rfl; simp at hT
  have hwne : v.flatMap (blockOf P S) ≠ [] := flatMap_blockOf_ne_nil P S v hvne
  -- the defect is `(D - A) S`
  have hΔ : cD (v.flatMap (blockOf P S)) - cA (v.flatMap (blockOf P S)) = (D - A) * sumS A D v := by
    rw [cD_flatMap_blockOf, cA_flatMap_blockOf, geom_sumS]
  unfold Closes at hcl
  rw [hΔ, cB_flatMap_blockOf] at hcl
  have hST : sumS A D v ∣ (cB (P ++ [true, false] ++ S) - cB X) * sumT A D v :=
    (dvd_add_right (dvd_mul_left _ _)).mp ((dvd_mul_left _ _).trans hcl)
  -- the commutator is `35 u` with `u` a `2,3`-unit
  have hc : cB (P ++ [true, false] ++ S) - cB X =
      (2 ^ 11 * 3 ^ 3 * (cD P * cA S)) * 35 := by
    have := cB_swap P S
    rw [← hX] at this
    linear_combination -this
  have hcop2 := fun m => ((delta_coprime hwne m).1)
  have hcop3 := fun m => ((delta_coprime hwne m).2)
  rw [hΔ] at hcop2 hcop3
  have hu : IsCoprime (sumS A D v) (2 ^ 11 * 3 ^ 3 * (cD P * cA S)) := by
    rw [cD_eq P, cA_eq S]
    exact (((hcop2 11).of_mul_left_right.mul_right (hcop3 3).of_mul_left_right).mul_right
      ((hcop2 _).of_mul_left_right.mul_right (hcop3 _).of_mul_left_right))
  rw [hc, mul_assoc] at hST
  have h35 : sumS A D v ∣ 35 * sumT A D v := hu.dvd_of_dvd_mul_left hST
  obtain ⟨k, hk⟩ := h35
  have hT0 := sumT_nonneg hA hD v
  have hF0 := sumF_nonneg hA hD v
  have hSeq := sumS_eq A D v
  have hSpos : 0 < sumS A D v := by linarith [sumT_pos hA hD v hT]
  have hk0 : 0 ≤ k := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hk35 : k ≤ 35 := by
    by_contra hbig
    push_neg at hbig
    nlinarith
  -- reduce modulo `D` using the first letter
  obtain ⟨b, l, rfl⟩ : ∃ b l, v = b :: l := by
    cases v with
    | nil => exact absurd rfl hvne
    | cons b l => exact ⟨b, l, rfl⟩
  have hcopDA : IsCoprime D (A ^ l.length) := by
    rw [hDdef, hAdef, cD_eq, cA_eq, ← pow_mul]
    exact (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  cases b
  · -- first block `X`: then `k = 0`, so `T = 0`
    simp only [sumS, sumT] at hk
    have hdvd : D ∣ (0 - k) * A ^ l.length := ⟨k * sumS A D l - 35 * sumT A D l, by linarith⟩
    have hD0 : D ∣ 0 - k := hcopDA.dvd_of_dvd_mul_right hdvd
    have hkz : 0 - k = 0 := Int.eq_zero_of_abs_lt_dvd hD0 (by rw [abs_lt]; constructor <;> linarith)
    have hk' : k = 0 := by linarith
    have hTpos := sumT_pos hA hD (false :: l) hT
    simp only [sumT] at hTpos
    rw [hk'] at hk
    nlinarith
  · -- first block `Y`: then `k = 35`, so `T = S` and `F = 0`
    simp only [sumS, sumT] at hk
    have hdvd : D ∣ (35 - k) * A ^ l.length := ⟨k * sumS A D l - 35 * sumT A D l, by linarith⟩
    have hD0 : D ∣ 35 - k := hcopDA.dvd_of_dvd_mul_right hdvd
    have hkz : 35 - k = 0 := Int.eq_zero_of_abs_lt_dvd hD0 (by rw [abs_lt]; constructor <;> linarith)
    have hk' : k = 35 := by linarith
    have hFpos := sumF_pos hA hD (true :: l) hF
    have hSeq' := sumS_eq A D (true :: l)
    simp only [sumS, sumT, sumF] at hFpos hSeq'
    rw [hk'] at hk
    nlinarith


/-! ## Rotation invariance -/

theorem rotation_invariant (u v : List Bool) :
    (∃ x : ℤ, wordMap (u ++ v) (x : ℚ) = x) ↔ (∃ y : ℤ, wordMap (v ++ u) (y : ℚ) = y) := by
  rw [exists_int_fixed_iff, exists_int_fixed_iff]
  exact ⟨closes_comm, closes_comm⟩

/-! ## Lists given by letter functions -/

theorem map_range_two (ψ : ℕ → Bool) (n : ℕ) (hn : 2 ≤ n) :
    (List.range n).map ψ = [ψ 0, ψ 1] ++ (List.range (n - 2)).map (fun k => ψ (2 + k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 0 + 2 + m := ⟨n - 2, by omega⟩
  rw [map_range_split ψ 0 m]
  simp

/-- The word with the letters at positions `i`, `i + 1` interchanged. -/
def swapFn (f : ℕ → Bool) (i k : ℕ) : Bool :=
  if k = i then f (i + 1) else if k = i + 1 then f i else f k

theorem swap_append (A B : List Bool) (x y : Bool) :
    (A ++ [x, y] ++ B).take A.length ++ (((A ++ [x, y] ++ B).drop A.length).take 2).reverse ++
      (A ++ [x, y] ++ B).drop (A.length + 2) = A ++ [y, x] ++ B := by
  simp

/-- The inline one-swap operation on a word given by a letter function. -/
theorem swap_map (f : ℕ → Bool) (i L : ℕ) (hL : i + 1 < L) :
    ((List.range L).map f).take i ++ ((((List.range L).map f).drop i).take 2).reverse ++
      ((List.range L).map f).drop (i + 2) = (List.range L).map (swapFn f i) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = i + 2 + m := ⟨L - (i + 2), by omega⟩
  rw [map_range_split f i m, map_range_split (swapFn f i) i m]
  have h := swap_append ((List.range i).map f) ((List.range m).map fun k => f (i + 2 + k))
    (f i) (f (i + 1))
  rw [List.length_map, List.length_range] at h
  rw [h]
  have hP : (List.range i).map (swapFn f i) = (List.range i).map f := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    rw [swapFn, if_neg (by omega), if_neg (by omega)]
  have hS : (List.range m).map (fun k => swapFn f i (i + 2 + k)) =
      (List.range m).map (fun k => f (i + 2 + k)) := by
    apply List.map_congr_left
    intro k _
    rw [swapFn, if_neg (by omega), if_neg (by omega)]
  have h1 : swapFn f i i = f (i + 1) := by rw [swapFn, if_pos rfl]
  have h2 : swapFn f i (i + 1) = f i := by rw [swapFn, if_neg (by omega), if_pos rfl]
  rw [hP, hS, h1, h2]

/-- Rotating a word given by a letter function. -/
theorem rotate_map (ψ φ : ℕ → Bool) (j m : ℕ) (h1 : ∀ k, k < m → ψ (j + k) = φ k)
    (h2 : ∀ k, k < j → ψ k = φ (m + k)) :
    ∃ U V, (List.range (j + m)).map ψ = U ++ V ∧ V ++ U = (List.range (m + j)).map φ := by
  refine ⟨(List.range j).map ψ, (List.range m).map (fun k => ψ (j + k)), ?_, ?_⟩
  · rw [List.range_add, List.map_append, List.map_map]
    rfl
  · rw [List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      exact h1 k hk
    · apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      exact h2 k hk

/-- A word of length `G n` whose `t`-th block of length `n` is `blk (v t)`. -/
theorem map_range_blocks (φ : ℕ → Bool) (blk : Bool → List Bool) (v : ℕ → Bool) (n : ℕ)
    (hb : ∀ t, (List.range n).map (fun k => φ (t * n + k)) = blk (v t)) (G : ℕ) :
    (List.range (G * n)).map φ = ((List.range G).map v).flatMap blk := by
  induction G with
  | zero => simp
  | succ G ih =>
    have e : ((List.map v [G]).flatMap blk) = blk (v G) := by simp
    rw [show (G + 1) * n = G * n + n by ring, List.range_add, List.map_append, ih,
      List.range_succ, List.map_append, List.flatMap_append, e, ← hb G, List.map_map]
    rfl

theorem divmod_eq (n t k : ℕ) (hk : k < n) : (t * n + k) / n = t ∧ (t * n + k) % n = k := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hk, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

theorem eq_of_mul_add {n t q k k' : ℕ} (hk : k < n) (hk' : k' < n) (h : t * n + k = q * n + k') :
    t = q ∧ k = k' := by
  obtain ⟨h1, h2⟩ := divmod_eq n t k hk
  obtain ⟨h3, h4⟩ := divmod_eq n q k' hk'
  rw [h] at h1 h2
  exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩

/-! ## The perturbed periodic word as a block arrangement -/

/-- An `n`-periodic word with the first two letters of block `q` interchanged. -/
def pert (h : ℕ → Bool) (n q k : ℕ) : Bool :=
  if k = q * n then h 1 else if k = q * n + 1 then h 0 else h k

/-- The mask: block `q` is the exceptional one. -/
def maskFn (h : ℕ → Bool) (q t : ℕ) : Bool := if t = q then !h 0 else h 0

/-- The two blocks with empty prefix and suffix `S`. -/
def blk (S : List Bool) (b : Bool) : List Bool :=
  if b then [] ++ [true, false] ++ S else [] ++ [false, true] ++ S

theorem blk_eq (S : List Bool) (b : Bool) : blk S b = [b, !b] ++ S := by
  cases b <;> rfl

theorem pert_blocks (h : ℕ → Bool) (n q : ℕ) (hn : 2 ≤ n) (hper : ∀ t k, h (t * n + k) = h k)
    (h10 : h 1 = !h 0) (t : ℕ) :
    (List.range n).map (fun k => pert h n q (t * n + k)) =
      blk ((List.range (n - 2)).map (fun k => h (2 + k))) (maskFn h q t) := by
  rw [map_range_two _ n hn, blk_eq]
  have e0 : pert h n q (t * n + 0) = maskFn h q t := by
    by_cases htq : t = q
    · subst htq
      rw [pert, if_pos (Nat.add_zero _), maskFn, if_pos rfl, h10]
    · have n1 : t * n + 0 ≠ q * n := fun e =>
        htq (eq_of_mul_add (k := 0) (k' := 0) (by omega) (by omega)
          (show t * n + 0 = q * n + 0 by rw [e, Nat.add_zero])).1
      have n2 : t * n + 0 ≠ q * n + 1 := fun e =>
        absurd (eq_of_mul_add (k := 0) (k' := 1) (by omega) (by omega) e).2 (by omega)
      rw [pert, if_neg n1, if_neg n2, hper, maskFn, if_neg htq]
  have e1 : pert h n q (t * n + 1) = !maskFn h q t := by
    by_cases htq : t = q
    · subst htq
      have n1 : t * n + 1 ≠ t * n := by omega
      rw [pert, if_neg n1, if_pos rfl, maskFn, if_pos rfl, Bool.not_not]
    · have n1 : t * n + 1 ≠ q * n := fun e =>
        absurd (eq_of_mul_add (k := 1) (k' := 0) (by omega) (by omega)
          (show t * n + 1 = q * n + 0 by rw [e, Nat.add_zero])).2 (by omega)
      have n2 : t * n + 1 ≠ q * n + 1 := fun e =>
        htq (eq_of_mul_add (k := 1) (k' := 1) (by omega) (by omega) e).1
      rw [pert, if_neg n1, if_neg n2, hper, maskFn, if_neg htq, h10]
  have eS : (List.range (n - 2)).map (fun k => pert h n q (t * n + (2 + k))) =
      (List.range (n - 2)).map (fun k => h (2 + k)) := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    have n1 : t * n + (2 + k) ≠ q * n := fun e =>
      absurd (eq_of_mul_add (k := 2 + k) (k' := 0) (by omega) (by omega)
        (show t * n + (2 + k) = q * n + 0 by rw [e, Nat.add_zero])).2 (by omega)
    have n2 : t * n + (2 + k) ≠ q * n + 1 := fun e =>
      absurd (eq_of_mul_add (k := 2 + k) (k' := 1) (by omega) (by omega) e).2 (by omega)
    rw [pert, if_neg n1, if_neg n2, hper]
  rw [e0, e1, eS]

/-! ## Mechanical words with a period -/

theorem mechLetter_mul_period (a n r : ℕ) (hn : 0 < n) (t k : ℕ) :
    mechLetter a n r (t * n + k) = mechLetter a n r k := by
  induction t with
  | zero => rw [zero_mul, zero_add]
  | succ t ih =>
    rw [show (t + 1) * n + k = n + (t * n + k) by ring, mechLetter_add_period a n r _ hn, ih]

theorem getElem!_map_range (f : ℕ → Bool) (L i : ℕ) (hi : i < L) :
    ((List.range L).map f)[i]! = f i := by
  simp [hi]

/-! ## Main theorem -/

/-- **Main theorem.** Let `w = mech (g a) (g n) r` with `g ≥ 2` and `0 < a < n`, a proper power
of a mechanical word. Interchanging two unlike adjacent letters at positions `i`, `i + 1` gives a
word whose composite of frozen-gap maps has no integer fixed point. -/
theorem mech_one_adjacent_swap_no_integer_fixed_point (g a n r i : ℕ) (hg : 2 ≤ g) (ha : 0 < a)
    (han : a < n) (hi : i + 1 < g * n)
    (hneq : (mech (g * a) (g * n) r)[i]! ≠ (mech (g * a) (g * n) r)[i + 1]!) :
    ¬ ∃ z : ℤ, wordMap ((mech (g * a) (g * n) r).take i ++
      (((mech (g * a) (g * n) r).drop i).take 2).reverse ++
      (mech (g * a) (g * n) r).drop (i + 2)) (z : ℚ) = z := by
  have hn : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hw : mech (g * a) (g * n) r = (List.range (g * n)).map (mechLetter a n (r / g)) := by
    rw [mech_eq_mechL]
    unfold mechL
    congr 1
    funext k
    exact mechLetter_scale a n r g k (by omega)
  have hper := mechLetter_mul_period a n (r / g) hn
  rw [hw] at hneq ⊢
  rw [getElem!_map_range _ _ _ (by omega), getElem!_map_range _ _ _ hi] at hneq
  rw [swap_map _ i (g * n) hi]
  generalize mechLetter a n (r / g) = f at hper hneq
  -- block coordinates of the swapped pair
  obtain ⟨q, j, hij, hjn⟩ : ∃ q j, i = q * n + j ∧ j < n :=
    ⟨i / n, i % n, by rw [mul_comm]; exact (Nat.div_add_mod i n).symm, Nat.mod_lt _ hn⟩
  have hqg : q < g := by
    have : q * n < g * n := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  -- the rotated letter function
  obtain ⟨h, hh⟩ : ∃ h : ℕ → Bool, ∀ k, h k = f (k + j) := ⟨fun k => f (k + j), fun _ => rfl⟩
  have hhper : ∀ t k, h (t * n + k) = h k := by
    intro t k
    rw [hh, hh, show t * n + k + j = t * n + (k + j) by ring, hper]
  have hf0 : f i = h 0 := by rw [hh, hij, hper, zero_add]
  have hf1 : f (i + 1) = h 1 := by
    rw [hh, hij, show q * n + j + 1 = q * n + (1 + j) by ring, hper]
  have h10 : h 1 = !h 0 := by
    rw [← hf0, ← hf1]
    revert hneq
    cases f i <;> cases f (i + 1) <;> decide
  obtain ⟨U, V, hUV, hVU⟩ := rotate_map (swapFn f i) (pert h n q) j (g * n - j)
    (by
      intro k hk
      unfold swapFn pert
      by_cases e1 : j + k = i
      · have c1 : k = q * n := by omega
        rw [if_pos e1, if_pos c1, hh, hij, show q * n + j + 1 = q * n + (1 + j) by ring, hper]
      · have c1 : ¬ k = q * n := by omega
        rw [if_neg e1, if_neg c1]
        by_cases e2 : j + k = i + 1
        · have c2 : k = q * n + 1 := by omega
          rw [if_pos e2, if_pos c2, hh, hij, hper, zero_add]
        · have c2 : ¬ k = q * n + 1 := by omega
          rw [if_neg e2, if_neg c2, hh, add_comm j k])
    (by
      intro k hk
      unfold swapFn pert
      have c1 : ¬ k = i := by omega
      have c2 : ¬ k = i + 1 := by omega
      have c3 : ¬ g * n - j + k = q * n := by omega
      have c4 : ¬ g * n - j + k = q * n + 1 := by omega
      rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, hh,
        show g * n - j + k + j = g * n + k by omega, hper])
  rw [show j + (g * n - j) = g * n by omega] at hUV
  rw [show g * n - j + j = g * n by omega, map_range_blocks (pert h n q)
    (blk ((List.range (n - 2)).map (fun k => h (2 + k)))) (maskFn h q) n
    (pert_blocks h n q hn2 hhper h10) g] at hVU
  rw [hUV, rotation_invariant, hVU]
  -- the mask has both letters
  set t' := if q = 0 then 1 else 0 with ht'
  have ht'g : t' < g := by rw [ht']; split_ifs <;> omega
  have ht'q : t' ≠ q := by rw [ht']; split_ifs <;> omega
  have hmq : maskFn h q q ∈ (List.range g).map (maskFn h q) :=
    List.mem_map.mpr ⟨q, List.mem_range.mpr hqg, rfl⟩
  have hmt : maskFn h q t' ∈ (List.range g).map (maskFn h q) :=
    List.mem_map.mpr ⟨t', List.mem_range.mpr ht'g, rfl⟩
  rw [maskFn, if_pos rfl] at hmq
  rw [maskFn, if_neg ht'q] at hmt
  have hT : true ∈ (List.range g).map (maskFn h q) := by
    cases h0 : h 0
    · rw [h0] at hmq; exact hmq
    · rw [h0] at hmt; exact hmt
  have hF : false ∈ (List.range g).map (maskFn h q) := by
    cases h0 : h 0
    · rw [h0] at hmt; exact hmt
    · rw [h0] at hmq; exact hmq
  exact carry_no_integer_fixed_point [] ((List.range (n - 2)).map (fun k => h (2 + k))) _ hT hF

/-- A concrete instance: `mech 2 6 0 = 001001` (`g = 2`, `a = 1`, `n = 3`) has unlike letters at
positions `1, 2`, so the hypotheses of the main theorem are satisfiable. -/
theorem mech_swap_example :
    mech (2 * 1) (2 * 3) 0 = [false, false, true, false, false, true] ∧
      (mech (2 * 1) (2 * 3) 0)[1]! ≠ (mech (2 * 1) (2 * 3) 0)[1 + 1]! := by
  decide

end FrozenGapMechSwap

open BalancedFrozenGap in
theorem solution (g a n r i : ℕ) (hg : 2 ≤ g) (ha : 0 < a) (han : a < n) (hi : i + 1 < g * n)
    (hneq : (mech (g * a) (g * n) r)[i]! ≠ (mech (g * a) (g * n) r)[i + 1]!) :
    ¬ ∃ z : ℤ, wordMap ((mech (g * a) (g * n) r).take i ++
      (((mech (g * a) (g * n) r).drop i).take 2).reverse ++
      (mech (g * a) (g * n) r).drop (i + 2)) (z : ℚ) = z :=
  FrozenGapMechSwap.mech_one_adjacent_swap_no_integer_fixed_point g a n r i hg ha han hi hneq
