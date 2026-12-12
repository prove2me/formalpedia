-- Prove2me | solution 1 for SandpileSharpHessianExt.sumFin_ge_elem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:20:24.499856+00:00
-- url     : https://prove2.me/submissions/b2ae935f-ea47-4df6-9e0d-af8d40248974

import Mathlib
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem sumFin_eq_aux : ∀ (n : Nat) (f : Fin n → Int), sumFin n f = ∑ k : Fin n, f k
  | 0, f => by simp [sumFin]
  | n+1, f => by
    rw [Fin.sum_univ_castSucc, sumFin, sumFin_eq_aux n]
    rfl

theorem solution {n : Nat} {f : Fin n → Int} (hf : ∀ k, 0 ≤ f k) (i : Fin n) :
    f i ≤ sumFin n f := by
  rw [sumFin_eq_aux]
  exact Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ i)
