-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm22_wf4_qtriv_trace_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:23:53.983852+00:00
-- url     : https://prove2.me/submissions/fe155b97-9da9-4ce8-9881-affb7d45ee25

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_53.hex_e4.Thm_NonTracialAsymmetricBsm_int_sq_nonneg

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (al be : Int) (hal : 0 ≤ al) (hbe : 0 ≤ be) :
    let ab := al * be
    let a2b := (al * al) * be
    let ab2 := ab * be
    let a2b2 := a2b * be
    let a3b2 := al * a2b2
    let a2b3 := a2b2 * be
    let a3b3 := a3b2 * be
    let t11 := 432 * a3b3 + 432 * a3b2 + 1260 * a2b2 + 576 * a2b + 577 * ab + 144 * al + 37
    let t22 := 6 * (72 * a3b2 + 121 * a2b3 + 96 * a2b + 225 * ab2 + 24 * al + 72 * be)
    0 < t11 + t22 := by
  have ha2 : 0 ≤ al * al := int_sq_nonneg al
  have hab : 0 ≤ al * be := int_mul_nonneg hal hbe
  have ha2b : 0 ≤ (al * al) * be := int_mul_nonneg ha2 hbe
  have hab2 : 0 ≤ (al * be) * be := int_mul_nonneg hab hbe
  have ha2b2 : 0 ≤ ((al * al) * be) * be := int_mul_nonneg ha2b hbe
  have ha3b2 : 0 ≤ al * (((al * al) * be) * be) := int_mul_nonneg hal ha2b2
  have ha2b3 : 0 ≤ (((al * al) * be) * be) * be := int_mul_nonneg ha2b2 hbe
  have ha3b3 : 0 ≤ (al * (((al * al) * be) * be)) * be := int_mul_nonneg ha3b2 hbe
  omega
