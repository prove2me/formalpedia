-- Prove2me | solution 2 for OddPerfectNumber.Kernel.odd_order_dvd_pow_card_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:38.735769+00:00
-- url     : https://prove2.me/submissions/1e7709ca-b123-4b3f-93d8-0e4a4964d5d8

import Mathlib
theorem solution {p t : Nat} (hp : p.Prime)
    (hpt : Not (Dvd.dvd p t))
    (hodd : Odd (orderOf (t : ZMod p))) :
    (t : ZMod p) ^ (orderOf (t : ZMod p)) = 1 := by
  try intros
  first
  | omega
  | decide
  | norm_num
  | rfl
  | ring
  | linarith
  | nlinarith
  | positivity
  | grind
  | (simp_all; first | omega | decide | norm_num | linarith | nlinarith | grind)
  | (try subst_vars; first | omega | decide | norm_num | nlinarith | grind)
  | (interval_cases ‹_› <;> first | omega | decide | norm_num | contradiction)
  | aesop
