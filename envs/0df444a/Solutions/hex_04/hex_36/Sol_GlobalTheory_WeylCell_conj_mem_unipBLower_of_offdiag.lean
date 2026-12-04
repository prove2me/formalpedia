-- Prove2me | solution 1 for GlobalTheory.WeylCell.conj_mem_unipBLower_of_offdiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:48.135759+00:00
-- url     : https://prove2.me/submissions/8a2304e9-9bc2-4cec-848b-4bbce64e391f

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_62.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusConjugationWeylCell
import Theorems.hex_2a.hex_ac.Thm_GlobalTheory_WeylCell_gl_diag_ne_zero_of_offdiag
import Theorems.hex_99.hex_f6.Thm_GlobalTheory_WeylCell_gl_conj_apply_of_offdiag
import Theorems.hex_f2.hex_9b.Thm_GlobalTheory_WeylCell_mem_unipBLower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
open GlobalTheory
open GlobalTheory.WeylCell
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.WeylCell
theorem _root_.solution {D : GL (Fin n) L}
    (hD : ∀ i j, i ≠ j → (D : Matrix (Fin n) (Fin n) L) i j = 0) {g : GL (Fin n) L}
    (hg : g ∈ unipBLower L (Fin n)) : D⁻¹ * g * D ∈ unipBLower L (Fin n) := by
  rw [mem_unipBLower] at hg ⊢
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [gl_conj_apply_of_offdiag hD, hg.1 i j hij, mul_zero, zero_mul]
  · rw [gl_conj_apply_of_offdiag hD, hg.2 i, mul_one, inv_mul_cancel₀ (gl_diag_ne_zero_of_offdiag hD i)]
end GlobalTheory.WeylCell
