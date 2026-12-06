-- Prove2me | Definitions.hex_10.hex_fa.Def_SscVisitClock
-- name    : SscVisitClock
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:27.115272+00:00
-- url     : https://prove2.me/theorems/10fa4801-8d06-55c1-accb-41e8951cf43d
-- title:
--   Time and space padding for the compiled TM
-- statement:
--   Charge the scheduling overhead and enlarge a tape interval bound without changing the run.

import Definitions.hex_2b.hex_20.Def_SscVisitMemory

namespace Ssc.D1.VisitClock

theorem allowance (B d W n : ℕ) (big : 2≤B) :
    n*(B^d*2^W+1)≤B^d*2^(W+Nat.clog 2 (n+1)+1) := by
  have slots : n≤2^Nat.clog 2 (n+1) := (Nat.le_succ n).trans (Nat.le_pow_clog (by decide) _)
  have pos : 0<B^d*2^W := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  calc
    _ ≤ 2^Nat.clog 2 (n+1)*(2*(B^d*2^W)) := Nat.mul_le_mul slots (by omega)
    _ = _ := by rw [pow_succ 2,pow_add]; ring

theorem double (N e W : ℕ) (big : 2≤N) : N^e*2^(W+1)≤N^(e+1)*2^W := by
  rw [pow_succ 2,pow_succ N]
  calc _ = N^e*2*2^W := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big)

theorem tape {q M word ans t a b} (h : @HaltsUsing q M word ans t a) (space : a≤b) : HaltsUsing M word ans t b := by
  obtain ⟨c,p,lo,hi,bits,run,stop,out,ok,left,right,cap,visited⟩ := h
  exact ⟨c,p,lo,hi,bits,run,stop,out,ok,left,right,cap.trans space,visited⟩

end Ssc.D1.VisitClock


