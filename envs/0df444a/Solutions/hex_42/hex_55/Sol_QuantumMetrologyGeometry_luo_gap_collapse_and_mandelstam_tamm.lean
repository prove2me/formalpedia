-- Prove2me | solution 1 for QuantumMetrologyGeometry.luo_gap_collapse_and_mandelstam_tamm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:29:56.613937+00:00
-- url     : https://prove2.me/submissions/97977248-6f15-4857-bafb-2fb64504088e

import Mathlib
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution
    (rmin rmax : Int) (hr0 : 0 < rmin) (hlt : rmin < rmax) :
    let pmin := rmin * rmin
    let pmax := rmax * rmax
    8 * (pmax + pmin) - 4 * ((pmax + pmin) + 2 * rmin * rmax) =
      4 * ((rmax - rmin) * (rmax - rmin)) ∧
    0 < pmax - pmin ∧ pmax - pmin < pmax + pmin ∧
    (pmax - pmin) * (pmax - pmin) + (2 * rmin * rmax) * (2 * rmin * rmax) =
      (pmax + pmin) * (pmax + pmin) := by
  intro pmin pmax
  refine ⟨by simp only [pmin, pmax]; ring, ?_, ?_, by simp only [pmin, pmax]; ring⟩
  · simp only [pmin, pmax]; nlinarith
  · simp only [pmin, pmax]; nlinarith
