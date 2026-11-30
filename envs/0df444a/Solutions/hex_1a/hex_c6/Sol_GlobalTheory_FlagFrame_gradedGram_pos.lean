-- Prove2me | solution 1 for GlobalTheory.FlagFrame.gradedGram_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:03:42.612667+00:00
-- url     : https://prove2.me/submissions/3ebed24a-f456-4e3b-970e-711cd06e7c87

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_c9.hex_2e.Thm_GlobalTheory_HermFrame_posDef_gradedGram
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution {K : Matrix (Fin n) (Fin n) ℂ} (h : K.PosDef) (i : Fin n) :
    0 < (gradedGram K i () ()).re ∧ (gradedGram K i () ()).im = 0 := by
  have := (posDef_iff.1 (posDef_gradedGram h i)).2 (fun _ => 1)
    (by intro e; simpa using congrFun e ())
  simp only [form_eq_sum, Finset.univ_unique, Finset.sum_singleton, one_mul, map_one,
    mul_one] at this
  exact ⟨(Complex.pos_iff.1 this).1, (Complex.pos_iff.1 this).2.symm⟩
end GlobalTheory.FlagFrame
