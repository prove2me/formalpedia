-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.srg_ceiling_breaking_necessary_condition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:55:04.665101+00:00
-- url     : https://prove2.me/submissions/614945cc-4f51-4d6e-b099-c56e7275be33

import Mathlib

set_option autoImplicit false

theorem solution (v k lam mu : Int)
    (hv : v ≥ 5) (hmu : mu ≥ 2)
    (hbreak : (2 * k * mu - 4 * k + 4 * mu - lam * lam) * v < 4 * mu) :
    lam * lam > 2 * k * (mu - 2) := by
  by_contra h
  push_neg at h
  have h1 : 2 * k * mu - 4 * k + 4 * mu - lam * lam ≥ 4 * mu := by nlinarith
  nlinarith
