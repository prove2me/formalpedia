-- Prove2me | solution 1 for TrifferentV2.sumNat_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:28:32.000857+00:00
-- url     : https://prove2.me/submissions/dacdf90a-f14d-4d78-b58c-de1c22e8a171

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_29.hex_64.Thm_TrifferentV2_sumNat_add

open TrifferentV2 TrifferentV2.F9

theorem solution {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat xs (fun x => sumNat ys (fun y => f x y)) =
    sumNat ys (fun y => sumNat xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [sumNat]
    induction ys with
    | nil => rfl
    | cons y yt ihy => simp only [sumNat]; rw [← ihy]
  | cons x xt ihx =>
    simp only [sumNat, ihx, sumNat_add]
