-- Prove2me | solution 2 for QuantumMetrologyGeometry.luo_gap_collapse_and_mandelstam_tamm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:33:20.833967+00:00
-- url     : https://prove2.me/submissions/a99d5f22-8195-4178-adcd-c167dd467eb6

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
  dsimp only
  have hpmin : 0 < rmin * rmin := Int.mul_pos hr0 hr0
  have hdiff : 0 < (rmax - rmin) * (rmax + rmin) := Int.mul_pos (by omega) (by omega)
  refine ⟨by grind, by grind, by omega, by grind⟩
