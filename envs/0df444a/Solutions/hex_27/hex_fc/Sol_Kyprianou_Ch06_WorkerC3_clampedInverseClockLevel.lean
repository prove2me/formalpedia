-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.clampedInverseClockLevel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:13:35.386224+00:00
-- url     : https://prove2.me/submissions/b5d4fce6-4578-4177-bdcb-9e698e3ea64d

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- Stopping a continuous increasing clock at its strict inverse clamps its value at the inverse level. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (h0 : L 0 w = 0) (r t : NNReal) :
    L ((min (t : WithTop NNReal) (inverseLocalTime L r w)).untopD 0) w =
      min (L t w) r := by
  cases hT : inverseLocalTime L r w using WithTop.recTopCoe with
  | top =>
    have hle : L t w ≤ r := by
      by_contra! h
      have hle : inverseLocalTime L r w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t,h,rfl⟩
      rw [hT] at hle
      exact WithTop.coe_ne_top (top_unique hle)
    rw [min_eq_left le_top, WithTop.untopD_coe, min_eq_left hle]
  | coe u =>
    have hu := (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hm hc h0 r u hT).1
    by_cases h : t ≤ u
    · have hle := (hm h).trans_eq hu
      rw [min_eq_left (WithTop.coe_le_coe.mpr h), WithTop.untopD_coe,
        min_eq_left hle]
    · have h' : u ≤ t := le_of_not_ge h
      have hle := hu.symm.le.trans (hm h')
      rw [min_eq_right (WithTop.coe_le_coe.mpr h'), WithTop.untopD_coe,
        min_eq_right hle, hu]
