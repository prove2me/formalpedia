-- Prove2me | solution 2 for PhoenixPeakSensitivityV2.phoenix_endpoint_below_sharp_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:19.55229+00:00
-- url     : https://prove2.me/submissions/6e195869-1b8d-462a-aca2-f70e98978f63

import Mathlib
import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2
theorem solution :
    qLt qMaxEpDiff qEpCeiling ∧
    qLt ⟨4749, 10, by decide⟩ qMaxEpDiff ∧ qLt qMaxEpDiff ⟨4750, 10, by decide⟩ ∧
    qLt ⟨8019, 10, by decide⟩ qEpCeiling ∧ qLt qEpCeiling ⟨8020, 10, by decide⟩ := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
