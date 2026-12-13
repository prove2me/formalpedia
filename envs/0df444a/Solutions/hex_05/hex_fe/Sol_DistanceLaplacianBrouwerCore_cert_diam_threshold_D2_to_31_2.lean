-- Prove2me | solution 2 for DistanceLaplacianBrouwerCore.cert_diam_threshold_D2_to_31
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.692839+00:00
-- url     : https://prove2.me/submissions/4da1b39e-e0c3-4cf5-9a29-d9961db7bc62

import Mathlib
import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore
theorem solution :
    smallDiamTable.all (fun p =>
      let D := p.1
      let s := p.2
      (3 * s * s ≥ 4 * D * D * D) &&
      (3 * (s - 1) * (s - 1) < 4 * D * D * D) &&
      checkDiamThreshold D (s + 3 * D)) = true := by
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
