-- Prove2me | solution 1 for ShiftedSemigroupCore.homogMem_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:56:32.611546+00:00
-- url     : https://prove2.me/submissions/6a3b6354-2db4-4ee5-8158-881ba6ac2031

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {A : Nat → Prop} {c p x : Nat} (h : HomogMem A c p x) :
    x ≤ p * c := by
  induction h with
  | zero => omega
  | @step0 p x _ ih =>
    have hmul : (p + 1) * c = p * c + c := Nat.succ_mul p c
    omega
  | @stepA p x a _ hac _ ih =>
    have hmul : (p + 1) * c = p * c + c := Nat.succ_mul p c
    omega
