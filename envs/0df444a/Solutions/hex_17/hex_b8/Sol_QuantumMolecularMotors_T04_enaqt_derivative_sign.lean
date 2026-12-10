-- Prove2me | solution 1 for QuantumMolecularMotors.T04_enaqt_derivative_sign
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:13:50.184416+00:00
-- url     : https://prove2.me/submissions/dfb0e7d9-8201-467e-b809-3aa349711523

import Theorems.hex_a5.hex_73.Thm_QuantumMolecularMotors_diff_of_sq

open QuantumMolecularMotors

theorem solution (A d : Int) (hA : 0 ≤ A) (hAd : A < d) :
    0 < d * d - A * A := by
  have h := (diff_of_sq d A).symm
  have hp : 0 < (d - A) * (d + A) := Int.mul_pos (by omega) (by omega)
  omega
