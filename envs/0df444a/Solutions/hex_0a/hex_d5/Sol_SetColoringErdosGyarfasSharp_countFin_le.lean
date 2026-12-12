-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.countFin_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:36:09.254143+00:00
-- url     : https://prove2.me/submissions/1d9add42-dbfd-48fc-a747-09388d384c9e

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
import Theorems.hex_b2.hex_cf.Thm_SetColoringErdosGyarfasSharp_sumFin_le_const

open SetColoringErdosGyarfasSharp

theorem solution (n : Nat) (p : Fin n → Bool) : countFin n p ≤ n := by
  unfold countFin
  have h := sumFin_le_const (fun i : Fin n => if p i then 1 else 0) 1 (fun i => by cases p i <;> decide)
  rw [Nat.mul_one] at h
  exact h
