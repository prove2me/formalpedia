-- Prove2me | solution 1 for TreeCoverHarmonicSharp.L_mul_sumUpTo_ge_triSum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:05:05.836253+00:00
-- url     : https://prove2.me/submissions/3115d767-abe0-487d-8476-fd57d8b75538

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (L : Nat) (d : Nat → Nat) (m : Nat)
    (hstep : ∀ j, j < m → j + 1 ≤ L * d j) :
    triSum m ≤ L * sumUpTo d m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    unfold triSum sumUpTo
    rw [Nat.mul_add]
    have h1 := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have h2 := hstep n (Nat.lt_succ_self n)
    exact Nat.add_le_add h1 h2
