-- Prove2me | solution 1 for TrifferentV2.sumNat_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:28:15.407085+00:00
-- url     : https://prove2.me/submissions/bf6d010c-d019-4f27-bae8-fcb11a7d20d8

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution {α : Type} (l : List α) (f g : α → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [sumNat, ih]
    omega
