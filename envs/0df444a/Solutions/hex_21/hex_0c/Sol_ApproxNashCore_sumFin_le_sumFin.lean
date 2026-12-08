-- Prove2me | solution 1 for ApproxNashCore.sumFin_le_sumFin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:12:07.559918+00:00
-- url     : https://prove2.me/submissions/cac6a596-8704-4843-ac94-72d46de50dbf

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem solution {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => unfold sumFin; omega
  | succ n ih =>
    unfold sumFin
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega
