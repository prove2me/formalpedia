-- Prove2me | solution 1 for BealCycle13.sophie_germain_q_mod12_eq_11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:40:11.874034+00:00
-- url     : https://prove2.me/submissions/f03b49d6-ca4c-4f0e-a928-5f45c2deac67

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem solution
    (ell : Nat) (hodd : ell % 2 = 1) (h3ell : ell % 3 ≠ 0) (h3q : (2 * ell + 1) % 3 ≠ 0) :
    ell % 6 = 5 ∧ (2 * ell + 1) % 12 = 11 ∧ (2 * ell + 1) % 3 = 2 ∧ (2 * ell + 1) % 4 = 3 := by
  have hmod6 : ell % 6 = 5 := by
    have hlt : ell % 6 < 6 := Nat.mod_lt ell (by decide)
    cases h : ell % 6 with
    | zero =>
      have : ell % 2 = 0 := by omega
      exact False.elim (by omega)
    | succ a =>
      cases a with
      | zero =>
        have : (2 * ell + 1) % 3 = 0 := by omega
        exact False.elim (h3q this)
      | succ b =>
        cases b with
        | zero =>
          have : ell % 2 = 0 := by omega
          exact False.elim (by omega)
        | succ c =>
          cases c with
          | zero =>
            have : ell % 3 = 0 := by omega
            exact False.elim (h3ell this)
          | succ d =>
            cases d with
            | zero =>
              have : ell % 2 = 0 := by omega
              exact False.elim (by omega)
            | succ e =>
              cases e with
              | zero => rfl
              | succ m =>
                rw [h] at hlt
                exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 6 m) hlt)
  refine ⟨hmod6, ?_, ?_, ?_⟩ <;> omega
