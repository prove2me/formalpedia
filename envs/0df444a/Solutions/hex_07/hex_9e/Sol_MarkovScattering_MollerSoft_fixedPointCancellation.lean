-- Prove2me | solution 1 for MarkovScattering.MollerSoft.fixedPointCancellation
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:20:57.381497+00:00
-- url     : https://prove2.me/submissions/27055a49-f736-47da-8e95-9a82650323bd

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped BigOperators

theorem solution
    (N D B : ℝ) (hD : D ≠ 0) : B * N / D - N * (B * D) / D ^ 2 = 0 := by
  field_simp
  ring
