-- Prove2me | solution 2 for BrauerEPRMatching.edmonds_dual_layer_cake_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:56:36.838789+00:00
-- url     : https://prove2.me/submissions/ddc38a0e-15d6-4409-8042-8014dc8611fc

theorem solution (d W_star W_odd y_sum z_odd_sum : Int) :
    (W_star + (d - 1) * y_sum) + (W_odd + (d - 1) * z_odd_sum)
      = (W_star + W_odd) + (d - 1) * (y_sum + z_odd_sum) := by
  rw [Int.mul_add]
  omega
