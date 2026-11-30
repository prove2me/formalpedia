-- Prove2me | solution 1 for RoughSurfaceScattering.besselJ0_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T07:23:54.824632+00:00
-- url     : https://prove2.me/submissions/0b6840e6-7a90-4d73-81d8-5b7628bbad44

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_72.hex_2b.Thm_RoughSurfaceScattering_besselJ0_integral
import Theorems.hex_c4.hex_1d.Thm_RoughSurfaceScattering_bessel_integral_asymptotics

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

theorem solution :
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * besselJ0 x -
        Real.sqrt (2 / Real.pi) * Real.cos (x - Real.pi / 4)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * deriv besselJ0 x +
        Real.sqrt (2 / Real.pi) * Real.sin (x - Real.pi / 4)) Filter.atTop (nhds 0) := by
  have e : besselJ0 = fun y : ℝ => 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (y * Real.sin θ) :=
    funext besselJ0_integral
  rw [e]
  exact bessel_integral_asymptotics
