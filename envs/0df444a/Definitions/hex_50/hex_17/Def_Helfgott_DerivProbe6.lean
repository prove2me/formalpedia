-- Prove2me | Definitions.hex_50.hex_17.Def_Helfgott_DerivProbe6
-- name    : Helfgott_DerivProbe6
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T05:51:50.46554+00:00
-- url     : https://prove2.me/theorems/50179744-eedf-54c4-b0d9-88a87ddf5333
-- title:
--   probe
-- statement:
--   F3half/Fone v2.

import Mathlib

open Real

theorem hasDerivAt_log_mul {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (fun r => Real.log (c * r)) (1 / r) r := by
  have h : HasDerivAt (fun y => c * y) c r := by simpa using (hasDerivAt_id r).const_mul c
  have := h.log (by positivity : c * r ≠ 0)
  convert this using 1
  field_simp

theorem hasDerivAt_F3half {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (fun r => -8 * (Real.log (c * r) + 2) / sqrt r)
      (4 * Real.log (c * r) * (1 / (r * sqrt r))) r := by
  have hs : (0:ℝ) < sqrt r := Real.sqrt_pos.2 hr
  have hss : sqrt r * sqrt r = r := Real.mul_self_sqrt hr.le
  have hss2 : sqrt r ^ 2 = r := by rw [sq, hss]
  have h1 := ((hasDerivAt_log_mul hc hr).add_const 2).const_mul (-8)
  have h2 := Real.hasDerivAt_sqrt hr.ne'
  have h := h1.div h2 hs.ne'
  have hv : ((-8 * (1 / r) * sqrt r - -8 * (Real.log (c * r) + 2) * (1 / (2 * sqrt r))) / sqrt r ^ 2)
      = 4 * Real.log (c * r) * (1 / (r * sqrt r)) := by
    have hcomm : Real.log (r * c) = Real.log (c * r) := by rw [mul_comm]
    field_simp
    rw [hss2, hcomm]
    ring
  rw [hv] at h
  exact h

theorem hasDerivAt_Fone {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (fun r => 2 * Real.log (c * r) ^ 2) (4 * Real.log (c * r) * (1 / r)) r := by
  have h := ((hasDerivAt_log_mul hc hr).pow 2).const_mul 2
  have hv : (2:ℝ) * (((2:ℕ):ℝ) * Real.log (c * r) ^ (2 - 1) * (1 / r))
      = 4 * Real.log (c * r) * (1 / r) := by
    norm_num
    ring
  rw [hv] at h
  exact h


