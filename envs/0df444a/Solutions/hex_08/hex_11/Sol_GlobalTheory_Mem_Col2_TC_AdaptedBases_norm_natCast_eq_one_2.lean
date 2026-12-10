-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.TC.AdaptedBases.norm_natCast_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:49:40.984486+00:00
-- url     : https://prove2.me/submissions/dc76cd70-3f68-44cb-9000-b9ab3d8d9dd0

import Mathlib
set_option autoImplicit false
noncomputable section
theorem solution {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : ¬ p ∣ k) : ‖(k : ℂ_[p])‖ = 1 := by
  have h : ‖(k : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hk)
  have e : ‖(k : ℂ_[p])‖ = ‖(k : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) k, norm_algebraMap']
  rw [e, h]
