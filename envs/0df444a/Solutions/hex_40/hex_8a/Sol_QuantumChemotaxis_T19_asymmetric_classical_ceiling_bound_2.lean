-- Prove2me | solution 2 for QuantumChemotaxis.T19_asymmetric_classical_ceiling_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:02:50.059511+00:00
-- url     : https://prove2.me/submissions/41992d1c-136e-4d27-9946-a75212aa4bb0

import Theorems.hex_f3.hex_6e.Thm_QuantumChemotaxis_T18_asymmetric_classical_ceiling_identity
import Theorems.hex_50.hex_43.Thm_QuantumChemotaxis_mul_sq_nonneg

open QuantumChemotaxis

theorem solution (Kp Kd : Int) (h1 : 0 ≤ Kp) (h2 : 0 ≤ Kd) :
    108 * (Kp * (Kp * Kd)) ≤ 16 * ((Kp + Kd) * ((Kp + Kd) * (Kp + Kd))) := by
  have h := T18_asymmetric_classical_ceiling_identity Kp Kd
  have hnn : 0 ≤ 4 * (4 * Kp + Kd) * ((Kp - 2 * Kd) * (Kp - 2 * Kd)) :=
    mul_sq_nonneg (4 * (4 * Kp + Kd)) (Kp - 2 * Kd) (by omega)
  omega
