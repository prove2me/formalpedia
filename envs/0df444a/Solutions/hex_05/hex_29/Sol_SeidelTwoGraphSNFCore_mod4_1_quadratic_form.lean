-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.mod4_1_quadratic_form
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:53:05.358432+00:00
-- url     : https://prove2.me/submissions/77243eb6-1e07-4f87-ae03-6de1efd39269

theorem solution (k : Nat) :
    ((4 * k + 1) * (4 * k)) % 4 = 0 := by
  have h : (4 * k + 1) * (4 * k) = 4 * ((4 * k + 1) * k) := by
    rw [Nat.mul_left_comm (4 * k + 1) 4 k]
  rw [h, Nat.mul_mod_right]
