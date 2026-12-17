-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a286048
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:22.250119+00:00
-- url     : https://prove2.me/submissions/5e34229b-b0a9-48ce-9d34-bb9fc563949c

import Mathlib
import Definitions.hex_19.hex_72.Def_Sublemma_Rem_oeis_a286048

set_option autoImplicit false

open Problem

/-!
# A286048: the transform is a concatenation of the 2-blocks 01 and 10

Write `t` for the Thue-Morse word, so `t (2 q) = t q` and `t (2 q + 1) = 1 - t q`: the word `t`
is a concatenation of the blocks 01 and 10, and 011 can only start at an even position.

Suppose the scan stands at an even position `2 q` before output letter `k`.
* If `t q = 0` and `t (q + 1) = 1`, then 011 starts there: the output is 1, the scan moves to
  `2 q + 3`, where no 011 starts, the next output is `t (2 q + 3) = 0`, and the scan moves to
  `2 q + 4`.
* Otherwise the two letters `t (2 q)`, `t (2 q + 1)` are copied (no 011 starts at `2 q + 1`), and
  the scan moves to `2 q + 2`.
In both cases the two output letters are 1, 0 or 0, 1 and the scan is again at an even position.
So among the output letters `2 j` and `2 j + 1` exactly one is 1, the n-th 1 has 0-based index
`2 n - 2` or `2 n - 1`, and `2 n - a n` is 1 or 0.
-/

-- Same block argument as the merged proof by @zarnab222-dev; the block case analysis is one split_ifs.
open Problem

theorem OMA.A286048_tm_odd (q : ℕ) : tm (2 * q + 1) = (tm q + 1) % 2 := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega), show (2 * q + 1) % 2 = 1 by omega,
    show (2 * q + 1) / 2 = q by omega, List.count_cons_self]
  omega

theorem OMA.A286048_tm_even (q : ℕ) : tm (2 * q) = tm q := by
  rcases q with _ | q
  · rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [show (2 * (q + 1)) % 2 = 0 by omega, show 2 * (q + 1) / 2 = q + 1 by omega]

/-- From an even scan position, the next two output letters are 1, 0 or 0, 1 and the scan is
again at an even position. -/
theorem OMA.A286048_block (k q : ℕ) (hq : pos k = 2 * q) :
    ((w k = 1 ∧ w (k + 1) = 0) ∨ (w k = 0 ∧ w (k + 1) = 1)) ∧ pos (k + 2) % 2 = 0 := by
  have e0 : tm (2 * q) = tm q := OMA.A286048_tm_even q
  have e1 : tm (2 * q + 1) = (tm q + 1) % 2 := OMA.A286048_tm_odd q
  have e2 : tm (2 * q + 2) = tm (q + 1) := OMA.A286048_tm_even (q + 1)
  have e3 : tm (2 * q + 3) = (tm (q + 1) + 1) % 2 := OMA.A286048_tm_odd (q + 1)
  have e4 : tm (2 * q + 4) = tm (q + 2) := OMA.A286048_tm_even (q + 2)
  have e5 : tm (2 * q + 5) = (tm (q + 2) + 1) % 2 := OMA.A286048_tm_odd (q + 2)
  have : tm q < 2 := Nat.mod_lt _ two_pos
  have : tm (q + 1) < 2 := Nat.mod_lt _ two_pos
  have : tm (q + 2) < 2 := Nat.mod_lt _ two_pos
  simp only [w, pos, hq]
  split_ifs <;> (try simp only [Nat.add_assoc, Nat.reduceAdd, true_and, false_and, or_false] at *) <;> omega

/-- Exactly `j` letters 1 precede output index `2 j`, where the scan is at an even position. -/
theorem OMA.A286048_count (j : ℕ) :
    Nat.count (fun k => w k = 1) (2 * j) = j ∧ pos (2 * j) % 2 = 0 := by
  induction j with
  | zero => simp [pos]
  | succ j ih =>
    obtain ⟨hw, h⟩ := OMA.A286048_block (2 * j) (pos (2 * j) / 2) (by omega)
    refine ⟨?_, h⟩
    rw [Nat.mul_succ, Nat.count_succ, Nat.count_succ, ih.1]
    rcases hw with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]

theorem solution : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℤ) - a n = 0 ∨ 2 * (n : ℤ) - a n = 1) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hc, hq⟩ := OMA.A286048_count j
  obtain ⟨hw, _⟩ := OMA.A286048_block (2 * j) _ (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hq)).symm
  unfold a
  rcases hw with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have := Nat.nth_count (p := fun k => w k = 1) h0
    rw [hc] at this
    simp [this]
    omega
  · have := Nat.nth_count (p := fun k => w k = 1) h1
    rw [Nat.count_succ, hc] at this
    simp [h0] at this
    simp [this]
    omega
