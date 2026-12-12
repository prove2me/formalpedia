-- Prove2me | solution 1 for HeilmannLiebCommutators.cmpMon_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:05:56.648912+00:00
-- url     : https://prove2.me/submissions/c2216564-75fd-4d92-90fb-2082f23cddbf

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V

open HeilmannLiebCommutators

theorem solution {xs ys : List Nat} (h : cmpMon xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact Ordering.noConfusion h
  | cons x xs ih =>
    cases ys with
    | nil => exact Ordering.noConfusion h
    | cons y ys =>
      dsimp only [cmpMon] at h
      cases h1 : Nat.blt x y with
      | true => rw [h1] at h; exact Ordering.noConfusion h
      | false =>
        rw [h1] at h
        cases h2 : Nat.beq x y with
        | true =>
          rw [h2] at h
          rw [Nat.eq_of_beq_eq_true h2, ih h]
        | false => rw [h2] at h; exact Ordering.noConfusion h
