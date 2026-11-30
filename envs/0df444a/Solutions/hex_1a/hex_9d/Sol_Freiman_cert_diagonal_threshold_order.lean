-- Prove2me | solution 1 for Freiman.cert_diagonal_threshold_order
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:18:18.745447+00:00
-- url     : https://prove2.me/submissions/f3ed9662-88c8-426c-bd67-be6556aae235

import Theorems.hex_9a.hex_cd.Thm_Freiman_cert_diagonal_order_from_factors
import Theorems.hex_f2.hex_08.Thm_Freiman_cert_diagonal_factorization
import Theorems.hex_5c.hex_00.Thm_Freiman_cert_diagonal_bilinear_interpolation
import Theorems.hex_72.hex_e1.Thm_Freiman_cert_diagonal_corners_nonnegative
import Theorems.hex_f4.hex_fb.Thm_Freiman_cert_field_lower_bound
import Theorems.hex_f9.hex_ff.Thm_Freiman_cert_cross_polynomial
import Theorems.hex_75.hex_63.Thm_Freiman_cert_threshold_cross_order
import Theorems.hex_cc.hex_03.Thm_Freiman_cert_threshold_denominator_positive
import Definitions.hex_3b.hex_18.Def_Freiman_certDiagonal

open Freiman

theorem solution :
    ∀ (w : CertDiagonalData), certDiagonalDataValid w → ∀ r s : ℝ, certRectangleMem w.rectangle r s → certDiagonalSide w r s → certThresholdVal w.upperThreshold r s ≤ certThresholdVal w.lowerThreshold r s := by
  exact cert_diagonal_order_from_factors cert_diagonal_factorization cert_diagonal_bilinear_interpolation cert_diagonal_corners_nonnegative cert_field_lower_bound cert_cross_polynomial cert_threshold_cross_order cert_threshold_denominator_positive
