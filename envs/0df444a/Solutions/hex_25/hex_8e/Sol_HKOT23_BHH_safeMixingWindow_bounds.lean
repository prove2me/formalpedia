-- Prove2me | solution 1 for HKOT23.BHH.safeMixingWindow_bounds
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:24:43.013984+00:00
-- url     : https://prove2.me/submissions/774951c2-800c-4ccc-b4c1-57e96763a99f

import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Mathlib
section
set_option autoImplicit false

namespace HKOT23.BHH



theorem twice_le_two_pow {r : ℕ} (hr : 0 < r) : 2*r ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith









end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {r : ℕ} (hr : 0 < r) :
    0 < HKOT23.BHH.safeMixingWindow r ∧ HKOT23.BHH.safeMixingWindow r ≤ 6*r ∧
      64*r^3 ≤ 2^HKOT23.BHH.safeMixingWindow r := by
  have hq : 0 < Nat.clog 2 (2*r) := Nat.clog_pos (by norm_num) (by omega)
  have hqr : Nat.clog 2 (2*r) ≤ r := Nat.clog_le_of_le_pow (HKOT23.BHH.twice_le_two_pow hr)
  have hp := Nat.le_pow_clog (by norm_num : 1 < 2) (2*r)
  have hp6 := pow_le_pow_left' hp 6
  have hr36 : r^3 ≤ r^6 := pow_le_pow_right' (by omega : 1 ≤ r) (by omega)
  refine ⟨by unfold HKOT23.BHH.safeMixingWindow; omega,by unfold HKOT23.BHH.safeMixingWindow; omega,?_⟩
  calc
    64*r^3 ≤ 64*r^6 := Nat.mul_le_mul_left 64 hr36
    _ = (2*r)^6 := by ring
    _ ≤ (2^Nat.clog 2 (2*r))^6 := hp6
    _ = 2^HKOT23.BHH.safeMixingWindow r := by rw [← pow_mul]; congr 1; unfold HKOT23.BHH.safeMixingWindow; omega
