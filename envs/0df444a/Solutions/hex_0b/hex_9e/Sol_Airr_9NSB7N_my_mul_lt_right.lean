-- Prove2me | solution 1 for Airr_9NSB7N.my_mul_lt_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:05:22.764975+00:00
-- url     : https://prove2.me/submissions/14c56414-d1b7-4984-9891-aa46a80c03d7

theorem solution {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have hm : c * a < c * b := Nat.mul_lt_mul_of_pos_left h hc
  have hm1 : a * c < c * b := Eq.subst (motive := fun z => z < c * b) (Nat.mul_comm c a) hm
  exact Eq.subst (motive := fun z => a * c < z) (Nat.mul_comm c b) hm1
