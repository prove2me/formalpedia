-- Prove2me | solution 2 for SandpileSharpHessianExt.sumFin_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:13:13.031168+00:00
-- url     : https://prove2.me/submissions/6c6d308b-e2f6-44a0-9f5d-a6c4d9b665d3

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {n : Nat} (f : Fin n → Int) (hf : ∀ k, f k = 0) : sumFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (fun k => hf _), hf ⟨m, Nat.lt_succ_self m⟩]
    omega
