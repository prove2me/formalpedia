-- Prove2me | solution 1 for SandpileSharpHessianExt.sumFin_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:15:52.804061+00:00
-- url     : https://prove2.me/submissions/c4816b50-efde-48e4-9eba-27ff073f6d39

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {n : Nat} (f : Fin n → Int) (hf : ∀ k, f k = 0) : sumFin n f = 0 := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih _ (fun k => hf _), hf]; rfl
