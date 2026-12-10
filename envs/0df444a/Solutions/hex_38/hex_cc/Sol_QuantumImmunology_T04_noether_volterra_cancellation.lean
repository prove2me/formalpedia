-- Prove2me | solution 1 for QuantumImmunology.T04_noether_volterra_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:24:35.739561+00:00
-- url     : https://prove2.me/submissions/3ab62060-bd9d-4ea3-9368-9efb848583dc

theorem solution (alpha beta d A : Int) :
    beta * (alpha * (1 - d * A)) + alpha * (-(beta * (1 - d * A))) = 0 := by
  rw [Int.mul_neg, ← Int.mul_assoc beta alpha, ← Int.mul_assoc alpha beta, Int.mul_comm beta alpha]
  omega
