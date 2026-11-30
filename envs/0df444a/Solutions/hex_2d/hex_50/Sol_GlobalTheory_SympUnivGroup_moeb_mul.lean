-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.moeb_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:28.058305+00:00
-- url     : https://prove2.me/submissions/70b35a24-e35d-4218-a4d5-ba50eada0b4b

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
import Theorems.hex_79.hex_57.Thm_GlobalTheory_SympUnivGroup_cx_mul
import Theorems.hex_63.hex_78.Thm_GlobalTheory_SympUnivGroup_cx_add
import Theorems.hex_cc.hex_f1.Thm_GlobalTheory_SympUnivGroup_den_eq
import Theorems.hex_eb.hex_a1.Thm_GlobalTheory_SympUnivGroup_moeb_eq
import Theorems.hex_7c.hex_af.Thm_GlobalTheory_SympUnivGroup_blocks_mul
import Theorems.hex_30.hex_7f.Thm_GlobalTheory_SympUnivGroup_den_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}
namespace GlobalTheory.SympUnivGroup
theorem _root_.solution (γ γ' : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hd : (den γ' τ).det ≠ 0) :
    moeb (γ * γ') τ = moeb γ (moeb γ' τ) := by
  obtain ⟨m1, m2, -, -⟩ := blocks_mul γ γ'
  have hW : moeb γ' τ * den γ' τ = cx γ'.mat.toBlocks₁₁ * τ + cx γ'.mat.toBlocks₁₂ := by
    rw [moeb_eq, Matrix.mul_assoc, nonsing_inv_mul _ (Ne.isUnit hd), Matrix.mul_one]
  have hnum : cx (γ * γ').mat.toBlocks₁₁ * τ + cx (γ * γ').mat.toBlocks₁₂ =
      (cx γ.mat.toBlocks₁₁ * moeb γ' τ + cx γ.mat.toBlocks₁₂) * den γ' τ := by
    have e : (cx γ.mat.toBlocks₁₁ * moeb γ' τ + cx γ.mat.toBlocks₁₂) * den γ' τ =
        cx γ.mat.toBlocks₁₁ * (moeb γ' τ * den γ' τ) + cx γ.mat.toBlocks₁₂ * den γ' τ := by
      rw [Matrix.add_mul, Matrix.mul_assoc]
    rw [m1, m2, cx_add, cx_add, cx_mul, cx_mul, cx_mul, cx_mul, e, hW, den_eq γ']
    noncomm_ring
  rw [moeb_eq (γ * γ'), hnum, den_mul γ γ' hd, Matrix.mul_inv_rev, Matrix.mul_assoc,
    ← Matrix.mul_assoc (den γ' τ), mul_nonsing_inv _ (Ne.isUnit hd), Matrix.one_mul]
  rfl
end GlobalTheory.SympUnivGroup
