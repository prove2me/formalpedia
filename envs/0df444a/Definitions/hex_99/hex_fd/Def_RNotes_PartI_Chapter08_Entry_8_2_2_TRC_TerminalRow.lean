-- Prove2me | Definitions.hex_99.hex_fd.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRow
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRow
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:33:26.625424+00:00
-- url     : https://prove2.me/theorems/99fd8cbf-a532-58a6-b891-c8f540b7c6d8
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow of the rnote repository at 10f18208.

import Definitions.hex_dd.hex_63.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_Base

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.2.2: terminal-row infrastructure for `terminalRow_eventually_ne`

Following dot's proof design (rnote branch research-dot/rnote-collaboration-20261001 @7ad1dda43d):
after dividing by the nonzero Casoratian `sVal - rVal`, the terminal row is a polynomial
`tp q a (m - j)` evaluated at `q ^ j`.  This file sets up that normal form and the
constant terms `b_k = tp q a k 0`, which are 6-periodic.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_Base

/-- The normalized terminal row as a function of the gap `k = m - j` and `x = q ^ j`. -/
noncomputable def tp (q a : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, x => 1 + x * q + a
  | k + 2, x => (1 + x * q) * tp q a (k + 1) (x * q) - tp q a k (x * q ^ 2)

/-- Normal form: `terminalRow q a (j + k) j = (sVal - rVal) * tp q a k (q ^ j)`. -/
theorem terminalRow_eq_tp (q a : ℂ) (hq : ‖q‖ < 1) :
    ∀ k j : ℕ, terminalRow q a (j + k) j = (sVal - rVal) * tp q a k (q ^ j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j
    match k, ih with
    | 0, _ =>
      simp only [Nat.add_zero, tp, mul_one]
      exact terminalRow_at_m q a hq j
    | 1, _ =>
      have hrec := terminalRow_recurrence q a hq (j + 1) j
      have hterm := terminalRow_terminal q a hq (j + 1)
      have hm := terminalRow_at_m q a hq (j + 1)
      have h2 : j + 2 = j + 1 + 1 := by ring
      rw [h2, hterm, hm] at hrec
      have : terminalRow q a (j + 1) j
          = (1 + q ^ (j + 1)) * (sVal - rVal) - -a * (sVal - rVal) := by
        linear_combination hrec
      rw [this]; simp only [tp]; ring
    | k + 2, ih =>
      have hrec := terminalRow_recurrence q a hq (j + (k + 2)) j
      have h1 := ih (k + 1) (by omega) (j + 1)
      have h0 := ih k (by omega) (j + 2)
      rw [show j + 1 + (k + 1) = j + (k + 2) by ring] at h1
      rw [show j + 2 + k = j + (k + 2) by ring] at h0
      rw [h1, h0] at hrec
      have : terminalRow q a (j + (k + 2)) j
          = (1 + q ^ (j + 1)) * ((sVal - rVal) * tp q a (k + 1) (q ^ (j + 1)))
            - (sVal - rVal) * tp q a k (q ^ (j + 2)) := by
        linear_combination hrec
      rw [this]; simp only [tp]
      rw [show q ^ (j + 1) = q ^ j * q by ring, show q ^ (j + 2) = q ^ j * q ^ 2 by ring]
      ring

/-- The Casoratian is nonzero. -/
theorem casoratian_ne_zero : sVal - rVal ≠ 0 := sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)

/-- Reduction: nonvanishing of `tp` at `(m - j, q ^ j)` gives nonvanishing of the terminal row. -/
theorem terminalRow_ne_of_tp (q a : ℂ) (hq : ‖q‖ < 1) {m j : ℕ} (hj : j ≤ m)
    (h : tp q a (m - j) (q ^ j) ≠ 0) : terminalRow q a m j ≠ 0 := by
  have := terminalRow_eq_tp q a hq (m - j) j
  rw [show j + (m - j) = m by omega] at this
  rw [this]; exact mul_ne_zero casoratian_ne_zero h

/-- At `x = 0` the recurrence is the period-six recurrence `b (k+2) = b (k+1) - b k`. -/
theorem tp_zero_succ_succ (q a : ℂ) (k : ℕ) :
    tp q a (k + 2) 0 = tp q a (k + 1) 0 - tp q a k 0 := by
  simp [tp]

/-- The constant terms are 6-periodic. -/
theorem tp_zero_periodic (q a : ℂ) (k : ℕ) : tp q a (k + 6) 0 = tp q a k 0 := by
  have e := fun n => tp_zero_succ_succ q a n
  have h5 := e (k + 4); have h4 := e (k + 3); have h3 := e (k + 2)
  have h2 := e (k + 1); have h1 := e k
  rw [h5, h4, h3, h2, h1]; ring

/-- The six constant-term values `1, 1+a, a, -1, -1-a, -a`. -/
theorem tp_zero_values (q a : ℂ) :
    tp q a 0 0 = 1 ∧ tp q a 1 0 = 1 + a ∧ tp q a 2 0 = a ∧
    tp q a 3 0 = -1 ∧ tp q a 4 0 = -1 - a ∧ tp q a 5 0 = -a := by
  refine ⟨by simp [tp], by simp [tp], ?_, ?_, ?_, ?_⟩ <;> simp [tp] <;> ring

end RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow


