-- Prove2me | solution 1 for GKSLClosureThermalRicci.bohr_rwa_imaginary_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:02:22.079781+00:00
-- url     : https://prove2.me/submissions/ae6da61f-3d3b-4877-92d5-8b6ef2b00224

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (omega vx vy : Int) :
    let iw_re := -(omega * vy)
    let iw_im := omega * vx
    ((iw_re * vx + iw_im * vy) + (vx * iw_re + vy * iw_im) = 0) ∧
    ((iw_re * vy - iw_im * vx) + (vx * iw_im - vy * iw_re) = 0) := by
  grind
