-- Prove2me | solution 1 for Airr_9NSB7N.monotone_N_envelope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:06:24.203167+00:00
-- url     : https://prove2.me/submissions/dbf24bce-7d98-4422-bbf9-371ce4d9fdc8

import Theorems.hex_bd.hex_fa.Thm_Airr_9NSB7N_my_sub_add_cancel

open Airr_9NSB7N

theorem solution (N0 N c : Nat) (hN : N0 <= N) (hc : c <= N0 * N0) :
    (N0 * N0 - c) * (N * N) <= (N * N - c) * (N0 * N0) := by
  have hsq : N0 * N0 <= N * N := Nat.mul_le_mul hN hN
  have hcN : c <= N * N := Nat.le_trans hc hsq
  let a := N0 * N0 - c
  let b := N * N - c
  have ha : a + c = N0 * N0 := my_sub_add_cancel c (N0 * N0) hc
  have hb : b + c = N * N := my_sub_add_cancel c (N * N) hcN
  have hab : a <= b := Nat.sub_le_sub_right hsq c
  have h1 : a * (b + c) = a * b + a * c := Nat.mul_add a b c
  have h2 : b * (a + c) = b * a + b * c := Nat.mul_add b a c
  have h3 : a * b = b * a := Nat.mul_comm a b
  have h4 : a * c <= b * c := Nat.mul_le_mul_right c hab
  have h5 : a * b + a * c <= a * b + b * c := Nat.add_le_add_left h4 (a * b)
  have h5a : a * (b + c) <= a * b + b * c :=
    Eq.subst (motive := fun z => z <= a * b + b * c) (Eq.symm h1) h5
  have h5b : a * (b + c) <= b * a + b * c :=
    Eq.subst (motive := fun z => a * (b + c) <= z + b * c) h3 h5a
  have h6 : a * (b + c) <= b * (a + c) :=
    Eq.subst (motive := fun z => a * (b + c) <= z) (Eq.symm h2) h5b
  have h7 : a * (N * N) <= b * (a + c) :=
    Eq.subst (motive := fun z => a * z <= b * (a + c)) hb h6
  exact Eq.subst (motive := fun z => a * (N * N) <= b * z) ha h7
