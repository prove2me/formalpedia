-- Prove2me | solution 1 for GlobalTheory.IdealQuot.commGroup_mul_mul_eq_mul_mul_div
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:36:55.575745+00:00
-- url     : https://prove2.me/submissions/ba018c49-1462-4f48-983a-054b1e72e649

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {R : Type*} [CommRing R] (Y P Q C s a : R) (e2 : P * Q * C = Y) :
    Y * (s * a) = P * ((Q * s) * (C * a)) := by
  subst e2; ring
