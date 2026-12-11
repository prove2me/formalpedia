-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T02_classical_3state_one_third_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:59:52.072378+00:00
-- url     : https://prove2.me/submissions/cf5b0fdc-8d0a-4c2f-8a71-0f29905efb14

import Theorems.hex_76.hex_d0.Thm_QuantumEnzymeCatalysis_T01_classical_3state_sos_identity
import Theorems.hex_fe.hex_97.Thm_QuantumEnzymeCatalysis_sq_nonneg

open QuantumEnzymeCatalysis

theorem solution (s kp : Int) :
    6 * (s * kp * (s + kp + 1)) ≤ 2 * ((s * kp + s + kp) * (s * kp + s + kp)) := by
  have h := T01_classical_3state_sos_identity s kp
  have q1 : 0 ≤ (s * kp - s) * (s * kp - s) := sq_nonneg _
  have q2 : 0 ≤ (s * kp - kp) * (s * kp - kp) := sq_nonneg _
  have q3 : 0 ≤ (s - kp) * (s - kp) := sq_nonneg _
  omega
