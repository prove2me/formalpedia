-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.B2_4_2Law_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T08:48:52.386051+00:00
-- url     : https://prove2.me/submissions/f7d12ac6-1e34-42ed-89ae-1dc8de82d61e

import Mathlib
import Definitions.hex_ff.hex_1c.Def_OAIQ254M003
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_ca.hex_49.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_inv_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_ee.hex_b5.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_B2_4_2Den_sound
import Theorems.hex_63.hex_7a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_B2_4_2Raw_sound

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_Terminal2_4_2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators
lemma B2_4_2_below : below (shape 2 4 2) = [
  (shape 0 2 2),
  (shape 0 3 1),
  (shape 0 4 0),
  (shape 1 1 2),
  (shape 1 2 1),
  (shape 1 3 0),
  (shape 2 0 2),
  (shape 2 1 1),
  (shape 2 2 0)] := by decide +kernel
lemma B2_4_2Den_positive : 0 < B2_4_2Den.lower := by decide +kernel
lemma B2_4_2Law_check_0_2_2 : contains (.mul (B2_4_2Raw (shape 0 2 2)) (.inv B2_4_2Den)) (B2_4_2Table (shape 0 2 2)) = true := by decide +kernel
lemma B2_4_2Law_check_0_3_1 : contains (.mul (B2_4_2Raw (shape 0 3 1)) (.inv B2_4_2Den)) (B2_4_2Table (shape 0 3 1)) = true := by decide +kernel
lemma B2_4_2Law_check_0_4_0 : contains (.mul (B2_4_2Raw (shape 0 4 0)) (.inv B2_4_2Den)) (B2_4_2Table (shape 0 4 0)) = true := by decide +kernel
lemma B2_4_2Law_check_1_1_2 : contains (.mul (B2_4_2Raw (shape 1 1 2)) (.inv B2_4_2Den)) (B2_4_2Table (shape 1 1 2)) = true := by decide +kernel
lemma B2_4_2Law_check_1_2_1 : contains (.mul (B2_4_2Raw (shape 1 2 1)) (.inv B2_4_2Den)) (B2_4_2Table (shape 1 2 1)) = true := by decide +kernel
lemma B2_4_2Law_check_1_3_0 : contains (.mul (B2_4_2Raw (shape 1 3 0)) (.inv B2_4_2Den)) (B2_4_2Table (shape 1 3 0)) = true := by decide +kernel
lemma B2_4_2Law_check_2_0_2 : contains (.mul (B2_4_2Raw (shape 2 0 2)) (.inv B2_4_2Den)) (B2_4_2Table (shape 2 0 2)) = true := by decide +kernel
lemma B2_4_2Law_check_2_1_1 : contains (.mul (B2_4_2Raw (shape 2 1 1)) (.inv B2_4_2Den)) (B2_4_2Table (shape 2 1 1)) = true := by decide +kernel
lemma B2_4_2Law_check_2_2_0 : contains (.mul (B2_4_2Raw (shape 2 2 0)) (.inv B2_4_2Den)) (B2_4_2Table (shape 2 2 0)) = true := by decide +kernel
lemma B2_4_2Law_check (u : Shape) (hu : u ∈ below (shape 2 4 2)) :
    contains (.mul (B2_4_2Raw u) (.inv B2_4_2Den)) (B2_4_2Table u) = true := by
  rw [B2_4_2_below] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact B2_4_2Law_check_0_2_2
  · exact B2_4_2Law_check_0_3_1
  · exact B2_4_2Law_check_0_4_0
  · exact B2_4_2Law_check_1_1_2
  · exact B2_4_2Law_check_1_2_1
  · exact B2_4_2Law_check_1_3_0
  · exact B2_4_2Law_check_2_0_2
  · exact B2_4_2Law_check_2_1_1
  · exact B2_4_2Law_check_2_2_0
lemma B2_4_2Law_sound_oai (u : Shape) :
    (B2_4_2Law u).Encloses (stageBLaw (shape 2 4 2) u : ℝ) := by
  by_cases hu : u ∈ below (shape 2 4 2)
  · have h := contains_sound (Ball.mul_sound (B2_4_2Raw_sound u hu)
      (Ball.inv_sound B2_4_2Den_sound B2_4_2Den_positive)) (B2_4_2Law_check u hu)
    simpa only [B2_4_2Law, hu, ite_true, if_true, stageBLaw, splitLaw,
      Rat.cast_div, Rat.cast_mul, Rat.cast_inv, div_eq_mul_inv] using h
  · simp only [B2_4_2Law, hu, ite_false, if_false, stageBLaw, splitLaw, Rat.cast_zero]
    simpa only [Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.B2_4_2Law_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.B2_4_2Law_sound_oai
