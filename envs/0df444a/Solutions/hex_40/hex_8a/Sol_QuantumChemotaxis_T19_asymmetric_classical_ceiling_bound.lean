-- Prove2me | solution 1 for QuantumChemotaxis.T19_asymmetric_classical_ceiling_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:02:13.587026+00:00
-- url     : https://prove2.me/submissions/783047cb-94eb-494a-8584-c0822a61d197

import Mathlib.Tactic

theorem solution (Kp Kd : Int) (h1 : 0 ≤ Kp) (h2 : 0 ≤ Kd) :
    108 * (Kp * (Kp * Kd)) ≤ 16 * ((Kp + Kd) * ((Kp + Kd) * (Kp + Kd))) := by
  have : 16 * ((Kp + Kd) * ((Kp + Kd) * (Kp + Kd))) - 108 * (Kp * (Kp * Kd)) = 4 * (4 * Kp + Kd) * ((Kp - 2 * Kd) * (Kp - 2 * Kd)) := by ring
  nlinarith [mul_nonneg (by linarith : (0:Int) ≤ 4*Kp+Kd) (sq_nonneg (Kp - 2*Kd))]
