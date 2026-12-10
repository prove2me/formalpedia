-- Prove2me | solution 1 for QuantumMolecularMotors.T03_enaqt_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:13:33.520929+00:00
-- url     : https://prove2.me/submissions/e74e997f-67db-460c-bec4-4cbb16a26d8e

theorem solution (d y : Int) :
    d * (2 * d + y) = d * d + d * y + d * d := by
  rw [Int.mul_add]
  have h : d * (2 * d) = d * d + d * d := by
    have : 2 * d = d + d := by omega
    rw [this, Int.mul_add]
  omega
