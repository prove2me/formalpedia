-- Prove2me | solution 1 for SpecialRelativity.time_dilation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:57:33.30426+00:00
-- url     : https://prove2.me/submissions/b8f765ac-0ea2-423b-b4be-b4039d99b02b

import Definitions.hex_b6.hex_24.Def_SpecialRelativity

set_option autoImplicit false

open SpecialRelativity

theorem solution (a v : Sp) (hv0 : v 0 = 1) (hsp : spatialSpeed v < 1) (t₁ t₂ : ℝ) :
    properTime (fun t => a + t • v) t₁ t₂
      = Real.sqrt (1 - spatialSpeed v ^ 2) * (t₂ - t₁) := by
  have hderiv : ∀ t : ℝ, deriv (fun t : ℝ => a + t • v) t = v := by
    intro t
    simpa using (((hasDerivAt_id t).smul_const v).const_add a).deriv
  have hspeed : spatialSpeed v ^ 2 = (v 1)^2 + (v 2)^2 + (v 3)^2 := by
    unfold spatialSpeed
    exact Real.sq_sqrt (by positivity)
  have hmink : -mink v v = 1 - spatialSpeed v ^ 2 := by
    rw [hspeed]
    unfold mink
    rw [hv0]
    ring
  simp [properTime, hderiv, hmink, mul_comm]

