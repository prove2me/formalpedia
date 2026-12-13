-- Prove2me | solution 2 for Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_traces
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:45.173463+00:00
-- url     : https://prove2.me/submissions/467e1e9e-bee2-47cb-8790-b87a65c6e3c1

import Mathlib
import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt
theorem solution :
    mat4Tr pauliL0 = GInt.zero ∧
    mat4Tr (mat4Mul pauliL0 pauliL0) = ⟨12, 0⟩ ∧
    mat4Tr (mat4Mul (mat4Mul pauliL0 pauliL0) pauliL0) = ⟨-24, 0⟩ := by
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
