-- Prove2me | solution 1 for EnvyFreeCakeCore.sumFin_le_sumFin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:08:19.446717+00:00
-- url     : https://prove2.me/submissions/ca76b032-4ecf-4e23-aa64-3a85f57d17bf

import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D

open EnvyFreeCakeCore

theorem solution {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => unfold sumFin; omega
  | succ n ih =>
    unfold sumFin
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega
