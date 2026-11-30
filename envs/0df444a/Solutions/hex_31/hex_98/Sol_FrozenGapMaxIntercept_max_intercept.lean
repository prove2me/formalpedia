-- Prove2me | solution 1 for FrozenGapMaxIntercept.max_intercept
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T05:10:10.162507+00:00
-- url     : https://prove2.me/submissions/681aeb77-5fca-44eb-86cd-6c702b4d87d7

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# The maximal intercept for fixed letter counts

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), every word `W` with `U`
letters `1` and `V` letters `2` satisfies `F_W(y) ≤ F_{2^V 1^U}(y)` for every `y`
(`max_intercept`); at `y = 0` this is `B_W ≤ B_{2^V 1^U}` for the intercepts `B = D F(0)`.  The
closed form is `F_{2^V 1^U}(0) = (7/81) (Σ_{j=1}^U a^j + a^U Σ_{j=1}^V b^j)`, `a = 2187/2048`,
`b = 59049/65536` (`max_intercept_formula`).

Proof.  Every composite is increasing, and `F₂ ∘ F₁ ≤ F₁ ∘ F₂` pointwise (they differ by a
positive constant), so moving a letter `1`
to the right past a run of `2`s increases the composite; induction on `W` then sorts it into
`2^V 1^U`.
-/


namespace FrozenGapMaxIntercept

open BalancedFrozenGap

theorem wordMap_append (u v : List Bool) (x : ℚ) :
    wordMap (u ++ v) x = wordMap v (wordMap u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => exact ih _

/-- Every composite is increasing. -/
theorem wordMap_mono (w : List Bool) : ∀ y y' : ℚ, y ≤ y' → wordMap w y ≤ wordMap w y' := by
  induction w with
  | nil => intro y y' h; exact h
  | cons b w ih =>
    intro y y' h
    apply ih
    cases b
    · show (2187 * y + 189) / 2048 ≤ (2187 * y' + 189) / 2048
      linarith
    · show (59049 * y + 5103) / 65536 ≤ (59049 * y' + 5103) / 65536
      linarith

/-- The adjacent swap `12 → 21` increases the composite. -/
theorem swap12 (y : ℚ) : wordMap [false, true] y ≤ wordMap [true, false] y := by
  show (59049 * ((2187 * y + 189) / 2048) + 5103) / 65536 ≤
    (2187 * ((59049 * y + 5103) / 65536) + 189) / 2048
  linarith

/-- Moving a letter `1` to the right past a block `2^V` increases the composite. -/
theorem push_one (V : ℕ) : ∀ y : ℚ,
    wordMap (false :: List.replicate V true) y ≤ wordMap (List.replicate V true ++ [false]) y := by
  induction V with
  | zero => intro y; exact le_refl _
  | succ V ih =>
    intro y
    have e1 : false :: List.replicate (V + 1) true = (false :: List.replicate V true) ++ [true] := by
      rw [List.replicate_succ']
      rfl
    have e2 : List.replicate (V + 1) true ++ [false] = List.replicate V true ++ [true, false] := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    calc wordMap (false :: List.replicate (V + 1) true) y
        = wordMap [true] (wordMap (false :: List.replicate V true) y) := by
          rw [e1, wordMap_append]
      _ ≤ wordMap [true] (wordMap (List.replicate V true ++ [false]) y) :=
          wordMap_mono _ _ _ (ih y)
      _ = wordMap [false, true] (wordMap (List.replicate V true) y) := by
          rw [wordMap_append]
          rfl
      _ ≤ wordMap [true, false] (wordMap (List.replicate V true) y) := swap12 _
      _ = wordMap (List.replicate (V + 1) true ++ [false]) y := by
          rw [e2, wordMap_append]

/-- **Maximal composite.**  Among words with the same letter counts, `2^V 1^U` (all letters `2`
first, then all letters `1`, chronologically) has the largest composite at every point; in
particular the largest intercept `B_W = D F_W(0)`. -/
theorem max_intercept (W : List Bool) : ∀ y : ℚ,
    wordMap W y ≤
      wordMap (List.replicate (W.count true) true ++ List.replicate (W.count false) false) y := by
  induction W with
  | nil => intro y; exact le_refl _
  | cons b W ih =>
    intro y
    cases b
    · have c1 : (false :: W).count false = W.count false + 1 := by simp
      have c2 : (false :: W).count true = W.count true := by simp
      rw [c1, c2]
      calc wordMap (false :: W) y = wordMap W (letterMap false y) := rfl
        _ ≤ wordMap (List.replicate (W.count true) true ++ List.replicate (W.count false) false)
              (letterMap false y) := ih _
        _ = wordMap (List.replicate (W.count false) false)
              (wordMap (false :: List.replicate (W.count true) true) y) := by
            rw [wordMap_append]
            rfl
        _ ≤ wordMap (List.replicate (W.count false) false)
              (wordMap (List.replicate (W.count true) true ++ [false]) y) :=
            wordMap_mono _ _ _ (push_one _ y)
        _ = wordMap (List.replicate (W.count true) true ++
              List.replicate (W.count false + 1) false) y := by
            rw [← wordMap_append, List.append_assoc, List.replicate_succ]
            rfl
    · have c1 : (true :: W).count false = W.count false := by simp
      have c2 : (true :: W).count true = W.count true + 1 := by simp
      rw [c1, c2]
      calc wordMap (true :: W) y = wordMap W (letterMap true y) := rfl
        _ ≤ wordMap (List.replicate (W.count true) true ++ List.replicate (W.count false) false)
              (letterMap true y) := ih _
        _ = wordMap (List.replicate (W.count true + 1) true ++
              List.replicate (W.count false) false) y := by
            rw [List.replicate_succ]
            rfl

/-- Composite of a run of letters `1`. -/
theorem run_one (n : ℕ) : ∀ y : ℚ, wordMap (List.replicate n false) y =
    (2187 / 2048 : ℚ) ^ n * y + 7 / 81 * ∑ j ∈ Finset.range n, (2187 / 2048 : ℚ) ^ (j + 1) := by
  induction n with
  | zero => intro y; simp [wordMap]
  | succ n ih =>
    intro y
    rw [List.replicate_succ]
    show wordMap (List.replicate n false) ((2187 * y + 189) / 2048) = _
    rw [ih, Finset.sum_range_succ]
    ring

/-- Composite of a run of letters `2`. -/
theorem run_two (n : ℕ) : ∀ y : ℚ, wordMap (List.replicate n true) y =
    (59049 / 65536 : ℚ) ^ n * y + 7 / 81 * ∑ j ∈ Finset.range n, (59049 / 65536 : ℚ) ^ (j + 1) := by
  induction n with
  | zero => intro y; simp [wordMap]
  | succ n ih =>
    intro y
    rw [List.replicate_succ]
    show wordMap (List.replicate n true) ((59049 * y + 5103) / 65536) = _
    rw [ih, Finset.sum_range_succ]
    ring

/-- **Closed form of the maximal intercept**: `F_{2^V 1^U}(0) = (7/81) (Σ_{j=1}^U a^j +
a^U Σ_{j=1}^V b^j)`, `a = 2187/2048`, `b = 59049/65536`. -/
theorem max_intercept_formula (U V : ℕ) :
    wordMap (List.replicate V true ++ List.replicate U false) 0 =
      7 / 81 * (∑ j ∈ Finset.range U, (2187 / 2048 : ℚ) ^ (j + 1) +
        (2187 / 2048 : ℚ) ^ U * ∑ j ∈ Finset.range V, (59049 / 65536 : ℚ) ^ (j + 1)) := by
  rw [wordMap_append, run_two, run_one]
  ring

/-- Example: `12` and `21` (counts `(1,1)`): `F_{12}(0) ≤ F_{21}(0)`. -/
example : wordMap [false, true] 0 ≤ wordMap [true, false] 0 := swap12 0

end FrozenGapMaxIntercept

open BalancedFrozenGap in
theorem solution (W : List Bool) (y : ℚ) :
    wordMap W y ≤
      wordMap (List.replicate (W.count true) true ++ List.replicate (W.count false) false) y :=
  FrozenGapMaxIntercept.max_intercept W y
