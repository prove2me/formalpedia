-- Prove2me | Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtGramOfImFormConst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtGramOfImFormConst
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:12:32.35094+00:00
-- url     : https://prove2.me/theorems/9259db52-650d-5c42-8fd5-1129b5258b2b
-- title:
--   Cont Diff At Gram Of Im Form Const
-- statement:
--   Definitions and structural lemmas for Cont Diff At Gram Of Im Form Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtGramOfImFormConst.lean

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Theorems.hex_a2.hex_07.Thm_GlobalTheory_HermFrame_form_add_left
import Theorems.hex_bf.hex_be.Thm_GlobalTheory_HermFrame_form_add_right
import Theorems.hex_a3.hex_29.Thm_GlobalTheory_HermFrame_form_smul_left
import Theorems.hex_d2.hex_5e.Thm_GlobalTheory_HermFrame_form_smul_right
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero


set_option autoImplicit false
open GlobalTheory
open scoped ContDiff
noncomputable section
namespace GlobalTheory
def imForm {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) :
    (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => (HermFrame.form H v w).im)
    (fun v v' w => by simp [HermFrame.form_add_left])
    (fun c v w => by
      rw [← Complex.coe_smul, HermFrame.form_smul_left]; simp)
    (fun v w w' => by simp [HermFrame.form_add_right])
    (fun c v w => by
      rw [← Complex.coe_smul, HermFrame.form_smul_right]; simp)
end GlobalTheory


