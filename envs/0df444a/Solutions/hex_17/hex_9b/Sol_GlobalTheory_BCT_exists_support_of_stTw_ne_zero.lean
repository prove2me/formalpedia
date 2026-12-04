-- Prove2me | solution 1 for GlobalTheory.BCT.exists_support_of_stTw_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:52:30.34537+00:00
-- url     : https://prove2.me/submissions/0fedee8c-7568-4cc5-b7b9-ec3761362dff

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
import Theorems.hex_06.hex_31.Thm_GlobalTheory_BCT_exists_ne_zero_of_clSum_ne_zero
import Theorems.hex_84.hex_59.Thm_GlobalTheory_BCT_nrmL_twConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.BCT
namespace GlobalTheory.BCT
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E)
    (Q : (w.adicCompletion E)[X]) (φ : GLw n w → ℂ) (h : stTw n w Q φ ≠ 0) :
    ∃ y, φ y ≠ 0 ∧ (nrmL n w y).val.charpoly = Q := by
  obtain ⟨δ, hδ, x, hx⟩ := exists_ne_zero_of_clSum_ne_zero _ _ _ _ _ h
  refine ⟨_, hx, ?_⟩
  rw [nrmL_twConj, ← (show (nrmL n w δ).val.charpoly = Q from hδ), Units.val_mul, Matrix.charpoly_mul_comm,
    ← Units.val_mul, mul_inv_cancel_left]
end GlobalTheory.BCT
