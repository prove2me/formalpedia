-- Prove2me | solution 1 for Freiman.lower_initial_family_matrix
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T12:58:29.431022+00:00
-- url     : https://prove2.me/submissions/b673c164-8a31-4f8c-bdfc-b52397e3a0f1

import Theorems.hex_1a.hex_19.Thm_Freiman_lower_initial_family_matrix_transfer
import Theorems.hex_ab.hex_64.Thm_Freiman_lower_initial_period_matrix
import Theorems.hex_e6.hex_a9.Thm_Freiman_lower_initial_period_positive
import Theorems.hex_df.hex_57.Thm_Freiman_lower_initial_run_positive
import Theorems.hex_df.hex_31.Thm_Freiman_lower_initial_run_matrix
import Theorems.hex_52.hex_9a.Thm_Freiman_lower_initial_family_normalization
import Definitions.hex_f3.hex_98.Def_Freiman_lowerInitialSeamData
import Definitions.hex_71.hex_ae.Def_Freiman_lowerInitialNData
import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Freiman

open scoped BigOperators

theorem solution (c : LowerInitialSeamCase) (n k p : ℕ) (hc : lowerInitialSeamZero c = decide (n=0)) : lowerInitialSeamLink c n k p := by
  exact lower_initial_family_matrix_transfer lower_initial_period_matrix lower_initial_period_positive lower_initial_run_positive lower_initial_run_matrix lower_initial_family_normalization c n k p hc
