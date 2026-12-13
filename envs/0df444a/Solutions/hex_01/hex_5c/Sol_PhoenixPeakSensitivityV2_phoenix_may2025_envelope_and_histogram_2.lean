-- Prove2me | solution 2 for PhoenixPeakSensitivityV2.phoenix_may2025_envelope_and_histogram
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:23.648571+00:00
-- url     : https://prove2.me/submissions/52ccd3e3-d1cf-4d8e-9c5b-f40f4b38afaf

import Mathlib
import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2
theorem solution :
    (2 + 6 + 11 + 10 + 2 = 31) ∧
    qLt ⟨67, 100, by decide⟩ ⟨21, 31, by decide⟩ ∧
    qLt ⟨3235, 10000, by decide⟩ (qSub qRatioHE16S qRatioHE19S) ∧
    qLt ⟨6663, 10000, by decide⟩ qRatioHE19S ∧ qLt qRatioHE19S ⟨6664, 10000, by decide⟩ ∧
    qLt ⟨9549, 10000, by decide⟩ qRatioHE21S ∧ qLt qRatioHE21S ⟨9550, 10000, by decide⟩ := by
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
