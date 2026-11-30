-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.pow_one_sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:27.760013+00:00
-- url     : https://prove2.me/submissions/b28182e6-d938-4d40-9d84-b53182e798fc

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution [IsUltrametricDist E] (P : Matrix (Fin r) (Fin r) E) (c s : E) (hP : P * P = s • P)
    (hζ : ‖1 - c * s‖ ≤ 1) (n : ℕ) : ∃ b : E, (1 - c • P) ^ n = 1 - b • P ∧ ‖b‖ ≤ ‖c‖ := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb, hbn⟩ := ih
    refine ⟨b * (1 - c * s) + c, ?_, ?_⟩
    · rw [pow_succ, hb, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hP, smul_smul]
      simp only [mul_sub, mul_one, add_smul, sub_smul, mul_smul]
      abel
    · calc ‖b * (1 - c * s) + c‖ ≤ max ‖b * (1 - c * s)‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ ‖c‖ := by
          refine max_le ?_ le_rfl
          rw [norm_mul]
          calc ‖b‖ * ‖1 - c * s‖ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left hζ (norm_nonneg _)
            _ ≤ ‖c‖ := by rw [mul_one]; exact hbn
end GlobalTheory.JR.UnitChar
