-- Prove2me | solution 1 for WorldLine.inertial_proper_time
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:02.738157+00:00
-- url     : https://prove2.me/submissions/a86fae8e-f332-476d-872a-e279a9603a02

import Definitions.hex_04.hex_fd.Def_WorldLine

set_option autoImplicit false

open WorldLine

theorem solution (a v : Sp) (hv : IsTimelike v) (t₁ t₂ : ℝ) :
    properTime (fun t => a + t • v) t₁ t₂ = Real.sqrt (-(mink v v)) * (t₂ - t₁) := by
  have hderiv : ∀ t : ℝ, deriv (fun t : ℝ => a + t • v) t = v := by
    intro t
    simpa using (((hasDerivAt_id t).smul_const v).const_add a).deriv
  simp [properTime, hderiv, mul_comm]

