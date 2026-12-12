-- Prove2me | solution 1 for SpectralSidonCore.hessenberg_d4_cycle_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:07:20.640646+00:00
-- url     : https://prove2.me/submissions/0bccd154-16ad-474a-a3b9-7264fa457064

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution
    (t s1 s2 s3 s4 u12 u23 u34 u13 u24 u14 : Int) :
    let d1 : Int := t - s1
    let d2 : Int := t - s2
    let d3 : Int := t - s3
    let d4 : Int := t - s4
    let p2 : Int := d2 * d1 - 2 * u12
    let p3 : Int := d3 * p2 - 2 * u23 * d1 - 4 * u13
    let p4 : Int := d4 * p3 - 2 * u34 * p2 - 4 * u24 * d1 - 8 * u14
    p4 = d1 * d2 * d3 * d4
       - 2 * u12 * d3 * d4
       - 2 * u23 * d1 * d4
       - 2 * u34 * d1 * d2
       - 4 * u13 * d4
       - 4 * u24 * d1
       - 8 * u14
       + 4 * u12 * u34 := by
  intro d1 d2 d3 d4 p2 p3 p4
  have hp2 : p2 = d1 * d2 - 2 * u12 := by
    change d2 * d1 - 2 * u12 = d1 * d2 - 2 * u12
    rw [Int.mul_comm d2 d1]
  have hp3 : p3 = d1 * d2 * d3 - 2 * u12 * d3 - 2 * u23 * d1 - 4 * u13 := by
    change d3 * p2 - 2 * u23 * d1 - 4 * u13 = _
    rw [hp2, Int.mul_sub, Int.mul_comm d3 (d1 * d2), Int.mul_comm d3 (2 * u12)]
  change d4 * p3 - 2 * u34 * p2 - 4 * u24 * d1 - 8 * u14 = _
  rw [hp3, hp2]
  have h1 : d4 * (d1 * d2 * d3 - 2 * u12 * d3 - 2 * u23 * d1 - 4 * u13) =
      d1 * d2 * d3 * d4 - 2 * u12 * d3 * d4 - 2 * u23 * d1 * d4 - 4 * u13 * d4 := by
    simp only [Int.mul_sub]
    rw [Int.mul_comm d4 (d1 * d2 * d3), Int.mul_comm d4 (2 * u12 * d3),
        Int.mul_comm d4 (2 * u23 * d1), Int.mul_comm d4 (4 * u13)]
  have h2 : 2 * u34 * (d1 * d2 - 2 * u12) = 2 * u34 * d1 * d2 - 4 * u12 * u34 := by
    rw [Int.mul_sub, ← Int.mul_assoc (2 * u34) d1 d2]
    have h4 : 2 * u34 * (2 * u12) = 4 * u12 * u34 := by
      have : (2 : Int) * 2 = 4 := rfl
      calc 2 * u34 * (2 * u12) = (2 * 2) * (u12 * u34) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 4 * u12 * u34 := by rw [this, Int.mul_assoc]
    rw [h4]
  rw [h1, h2]
  omega
