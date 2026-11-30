-- Prove2me | solution 1 for GlobalTheory.FlagFrame.form_gsVec_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:43:15.683644+00:00
-- url     : https://prove2.me/submissions/61df5deb-9621-4184-bd5d-6835d7c698e2

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
import Theorems.hex_4a.hex_62.Thm_GlobalTheory_FlagFrame_form_gsVec_single
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_FlagFrame_gsVec_eq_zero
import Theorems.hex_30.hex_b3.Thm_GlobalTheory_FlagFrame_form_expand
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
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution {K : Matrix (Fin n) (Fin n) ℂ} (h : K.PosDef) {k l : Fin n} (hlk : l < k) :
    form K (gsVec K k) (gsVec K l) = 0 := by
  rw [form_expand]
  refine Finset.sum_eq_zero fun b _ => ?_
  rcases lt_or_ge b k with hb | hb
  · rw [form_gsVec_single h hb, zero_mul]
  · rw [gsVec_eq_zero K (lt_of_lt_of_le hlk hb)]; simp
end GlobalTheory.FlagFrame
