-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.den_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:27:38.9007+00:00
-- url     : https://prove2.me/submissions/8df0917d-c287-4715-b9a2-0b825eddb494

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
    den (γ * γ') τ = den γ (moeb γ' τ) * den γ' τ := by
  obtain ⟨-, -, m3, m4⟩ := blocks_mul γ γ'
  have hW : moeb γ' τ * den γ' τ = cx γ'.mat.toBlocks₁₁ * τ + cx γ'.mat.toBlocks₁₂ := by
    rw [moeb_eq, Matrix.mul_assoc, nonsing_inv_mul _ (Ne.isUnit hd), Matrix.mul_one]
  have e : den γ (moeb γ' τ) * den γ' τ =
      cx γ.mat.toBlocks₂₁ * (moeb γ' τ * den γ' τ) + cx γ.mat.toBlocks₂₂ * den γ' τ := by
    rw [den_eq γ (moeb γ' τ), Matrix.add_mul, Matrix.mul_assoc]
  rw [den_eq (γ * γ'), m3, m4, cx_add, cx_add, cx_mul, cx_mul, cx_mul, cx_mul, e, hW, den_eq γ']
  noncomm_ring
end GlobalTheory.SympUnivGroup
