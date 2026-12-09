-- Prove2me | solution 1 for KoszulWordleCore.sumFinInt_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:10:47.567552+00:00
-- url     : https://prove2.me/submissions/92b9ec2d-821e-4af9-acb5-ee5f352c0a6f

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem solution {m : Nat} (f g : Fin m → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction m with
  | zero => unfold sumFinInt; omega
  | succ m ih => unfold sumFinInt; dsimp only; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega
