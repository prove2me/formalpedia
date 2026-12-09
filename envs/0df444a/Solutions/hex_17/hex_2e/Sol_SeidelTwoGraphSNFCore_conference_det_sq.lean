-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.conference_det_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:56:55.485988+00:00
-- url     : https://prove2.me/submissions/6c685fc9-9e6a-40ef-99f7-58b718e80b98

theorem solution (q k : Nat) :
    q ^ (2 * k + 1) * q ^ (2 * k + 1) = q ^ (4 * k + 2) := by
  rw [← Nat.pow_add]
  have heq : (2 * k + 1) + (2 * k + 1) = 4 * k + 2 := by omega
  rw [heq]
