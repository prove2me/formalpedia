-- Prove2me | solution 1 for HeilmannLiebCommutators.intEq_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:05:06.434866+00:00
-- url     : https://prove2.me/submissions/7c2e298c-43e9-4698-8e51-0a5426eec29c

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V

open HeilmannLiebCommutators

theorem solution {a b : Int} (h : intEq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
    | negSucc _ => exact Bool.noConfusion h
  | negSucc m =>
    cases b with
    | ofNat _ => exact Bool.noConfusion h
    | negSucc n => exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
