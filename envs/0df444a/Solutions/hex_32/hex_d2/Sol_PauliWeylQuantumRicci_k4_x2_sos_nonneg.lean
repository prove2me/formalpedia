-- Prove2me | solution 1 for PauliWeylQuantumRicci.k4_x2_sos_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:14:12.989535+00:00
-- url     : https://prove2.me/submissions/5ec8509f-d607-4f7c-b577-e8a602ea87b0

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
import Theorems.hex_b3.hex_84.Thm_PauliWeylQuantumRicci_int_sq_nonneg
import Theorems.hex_b0.hex_87.Thm_PauliWeylQuantumRicci_k4_x2_sos_identity

open PauliWeylQuantumRicci

theorem solution (x2 x3 x4 : Int) :
    4 * (2 * x2 * x2 + x2 * x3 + x2 * x4) ≤ 9 * (x2 * x2 + x3 * x3 + x4 * x4) := by
  have hid := k4_x2_sos_identity x2 x3 x4
  have s1 := int_sq_nonneg (x2 - 4 * x3)
  have s2 := int_sq_nonneg (x2 - 4 * x4)
  have s3 := int_sq_nonneg x3
  have s4 := int_sq_nonneg x4
  omega
