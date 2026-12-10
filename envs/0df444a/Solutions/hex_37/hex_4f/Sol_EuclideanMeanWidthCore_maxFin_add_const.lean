-- Prove2me | solution 1 for EuclideanMeanWidthCore.maxFin_add_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:56:43.92405+00:00
-- url     : https://prove2.me/submissions/6b745f20-aae7-4953-830e-bd9d2c58d110

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution (n : Nat) (f : Fin (n + 1) → Int) (c : Int) :
    maxFin n (fun i => f i + c) = maxFin n f + c := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [maxFin, ih]
    omega
