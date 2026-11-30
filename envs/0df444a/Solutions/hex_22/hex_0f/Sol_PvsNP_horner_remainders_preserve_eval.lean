-- Prove2me | solution 1 for PvsNP.horner_remainders_preserve_eval
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:11:34.323043+00:00
-- url     : https://prove2.me/submissions/f77cd221-b91d-4f2f-8ad0-9c5278f6c5c3

import Mathlib

set_option autoImplicit false

open Polynomial

theorem solution {R F : Type*} [CommRing R] [CommRing F]
    (embed : R →+* F) (x : F) (modulus : R[X])
    (vanishes : modulus.eval₂ embed x = 0)
    (digits : List R) (left right : R[X])
    (same : left.eval₂ embed x = right.eval₂ embed x) :
    (digits.foldl (fun acc bit => (X * acc + C bit) %ₘ modulus) left).eval₂ embed x =
      (digits.foldl (fun acc bit => X * acc + C bit) right).eval₂ embed x := by
  induction digits generalizing left right with
  | nil => exact same
  | cons bit tail ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [Polynomial.eval₂_modByMonic_eq_self_of_root vanishes]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C, same]

#print axioms solution
