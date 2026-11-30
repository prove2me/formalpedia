-- Prove2me | solution 1 for GlobalTheory.OffDiagK.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:59:58.648604+00:00
-- url     : https://prove2.me/submissions/5b7ff807-3fc5-46a0-a9a3-6a5c2b26edbc

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
import Theorems.hex_c7.hex_a9.Thm_GlobalTheory_OffDiagK_col_sum
import Theorems.hex_bb.hex_73.Thm_GlobalTheory_OffDiagK_row_sum
import Theorems.hex_01.hex_da.Thm_GlobalTheory_OffDiagK_other_side

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory GlobalTheory.OffDiagK
namespace GlobalTheory.OffDiagK
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : Mᴴ * Jm ε * M = Jm ε) :
    ∑ a, ∑ b, (fi ε b * sgn ε a - fi ε a * sgn ε b) * ‖M a b‖ ^ 2 = 0 := by
  have h1 : ∑ b, fi ε b * (∑ a, sgn ε a * ‖M a b‖ ^ 2) = ∑ b, fi ε b * sgn ε b := by
    simp only [col_sum ε M h]
  have h2 : ∑ a, fi ε a * (∑ b, sgn ε b * ‖M a b‖ ^ 2) = ∑ a, fi ε a * sgn ε a := by
    simp only [row_sum ε M (other_side ε M h)]
  simp only [Finset.mul_sum] at h1 h2
  rw [Finset.sum_comm] at h1
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ a, ∑ b, fi ε b * sgn ε a * ‖M a b‖ ^ 2) = ∑ a, ∑ b, fi ε b * (sgn ε a * ‖M a b‖ ^ 2) by
      simp only [mul_assoc],
    show (∑ a, ∑ b, fi ε a * sgn ε b * ‖M a b‖ ^ 2) = ∑ a, ∑ b, fi ε a * (sgn ε b * ‖M a b‖ ^ 2) by
      simp only [mul_assoc], h1, h2, sub_self]
end GlobalTheory.OffDiagK
