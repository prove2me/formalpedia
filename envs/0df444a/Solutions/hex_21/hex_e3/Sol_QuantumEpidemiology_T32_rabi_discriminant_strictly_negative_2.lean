-- Prove2me | solution 2 for QuantumEpidemiology.T32_rabi_discriminant_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:28:47.868312+00:00
-- url     : https://prove2.me/submissions/6d2317f9-89c2-405d-8503-ae7f659c76b7

import Theorems.hex_e2.hex_2e.Thm_QuantumEpidemiology_T31_rabi_discriminant_sos_identity
import Theorems.hex_4a.hex_ba.Thm_QuantumEpidemiology_mul_pos_int
import Theorems.hex_44.hex_0a.Thm_QuantumEpidemiology_sq_nonneg
import Theorems.hex_f9.hex_d3.Thm_QuantumEpidemiology_sq_pos_of_ne_zero

open QuantumEpidemiology

theorem solution (c w : Int) (hc : c ≠ 0) (hw : w ≠ 0) :
    0 < (w * w) * (1024 * ((w * w) * (w * w)) - 832 * ((c * c) * (w * w)) + 512 * ((c * c) * (c * c))) := by
  rw [T31_rabi_discriminant_sos_identity (c * c) (w * w)]
  have hw2 : 0 < w * w := sq_pos_of_ne_zero w hw
  have hc2 : 0 < c * c := sq_pos_of_ne_zero c hc
  have hc4 : 0 < (c * c) * (c * c) := mul_pos_int hc2 hc2
  have hsq : 0 ≤ (32 * (w * w) - 13 * (c * c)) * (32 * (w * w) - 13 * (c * c)) := sq_nonneg _
  have hpos : 0 < (32 * (w * w) - 13 * (c * c)) * (32 * (w * w) - 13 * (c * c)) + 343 * ((c * c) * (c * c)) := by
    have h343 : 0 < 343 * ((c * c) * (c * c)) := mul_pos_int (by omega) hc4
    omega
  exact mul_pos_int hw2 hpos
