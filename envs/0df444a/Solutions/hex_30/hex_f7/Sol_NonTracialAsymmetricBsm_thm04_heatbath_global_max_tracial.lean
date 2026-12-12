-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm04_heatbath_global_max_tracial
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:19:02.792871+00:00
-- url     : https://prove2.me/submissions/97246289-d8e7-49df-8560-a62cf6545f3f

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos
import Theorems.hex_53.hex_e4.Thm_NonTracialAsymmetricBsm_int_sq_nonneg

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (m a b : Int)
    (hm : 0 ≤ m) (ha : 0 < a) (hb : 0 < b) :
    0 < a * (m + 1) * ((m + 2) * (m + 2)) * (((m * m + 5 * m + 7) * a) + (m + 4) * b) ∧
    0 < ((m + 3) * (m + 3)) *
        (b * ((m + 2) * (m + 2) * (m + 3)) + a * ((m + 1) * (m + 2) * (m * m + 3 * m + 3))) := by
  have hm2 : 0 ≤ m * m := int_sq_nonneg m
  have h1 : 0 < m * m + 5 * m + 7 := by omega
  have h2 : 0 < (m * m + 5 * m + 7) * a := int_mul_pos h1 ha
  have h3 : 0 < (m + 4) * b := int_mul_pos (by omega) hb
  have h4 : 0 < a * (m + 1) := int_mul_pos ha (by omega)
  have h5 : 0 < (m + 2) * (m + 2) := int_mul_pos (by omega) (by omega)
  have hnum : 0 < a * (m + 1) * ((m + 2) * (m + 2)) * (((m * m + 5 * m + 7) * a) + (m + 4) * b) :=
    int_mul_pos (int_mul_pos h4 h5) (by omega)
  have hd1 : 0 < (m + 3) * (m + 3) := int_mul_pos (by omega) (by omega)
  have hd2 : 0 < b * ((m + 2) * (m + 2) * (m + 3)) :=
    int_mul_pos hb (int_mul_pos h5 (by omega))
  have hd3 : 0 < (m + 1) * (m + 2) * (m * m + 3 * m + 3) :=
    int_mul_pos (int_mul_pos (by omega) (by omega)) (by omega)
  have hd4 : 0 < a * ((m + 1) * (m + 2) * (m * m + 3 * m + 3)) := int_mul_pos ha hd3
  have hden : 0 < ((m + 3) * (m + 3)) *
      (b * ((m + 2) * (m + 2) * (m + 3)) + a * ((m + 1) * (m + 2) * (m * m + 3 * m + 3))) :=
    int_mul_pos hd1 (by omega)
  exact ⟨hnum, hden⟩
