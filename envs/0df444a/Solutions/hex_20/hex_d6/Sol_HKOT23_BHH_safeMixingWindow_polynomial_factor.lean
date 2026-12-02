-- Prove2me | solution 1 for HKOT23.BHH.safeMixingWindow_polynomial_factor
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:28:42.728662+00:00
-- url     : https://prove2.me/submissions/ec2cea6d-a37a-4b4c-98ca-6b9e49088fd0

import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {r : ℕ} (hr : 0 < r) :
    5^HKOT23.BHH.safeMixingWindow r ≤ (4*r)^18 := by
  let q := Nat.clog 2 (2*r)
  have hq : 0 < q := Nat.clog_pos (by norm_num) (by omega)
  have hpred : 2^(q-1) < 2*r := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hp : 2^q ≤ 4*r := by
    have he : q=q-1+1 := by omega
    rw [he,pow_succ]
    omega
  calc
    5^HKOT23.BHH.safeMixingWindow r ≤ 8^HKOT23.BHH.safeMixingWindow r := pow_le_pow_left' (by omega : 5 ≤ (8:ℕ)) _
    _ = (2^q)^18 := by
      rw [show (8:ℕ)=2^3 from rfl,← pow_mul,← pow_mul]
      congr 1
      change 3*(6*q)=q*18
      ring
    _ ≤ (4*r)^18 := pow_le_pow_left' hp _
