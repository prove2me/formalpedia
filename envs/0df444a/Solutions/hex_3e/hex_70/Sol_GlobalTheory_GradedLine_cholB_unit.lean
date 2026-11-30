-- Prove2me | solution 1 for GlobalTheory.GradedLine.cholB_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:03:01.226119+00:00
-- url     : https://prove2.me/submissions/cf7a85ab-d5ca-4f24-a82a-e45ddc29062d

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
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
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLine
open GlobalTheory.CholFrame
namespace GlobalTheory.GradedLine
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (f : E → ℂ) {x : E} (hx : f x ≠ 0) (v : E) :
    cholB (fun x => (of fun _ _ => f x : Matrix Unit Unit ℂ)) x v () () =
      dbar f x v * (f x)⁻¹ := by
  have hu : IsUnit (of fun _ _ => f x : Matrix Unit Unit ℂ).det := by
    rw [det_unique]; exact Ne.isUnit hx
  have h := congrFun (congrFun (nonsing_inv_mul _ hu) ()) ()
  simp only [mul_apply, Finset.univ_unique, Finset.sum_singleton, of_apply, one_apply_eq] at h
  have hi := eq_inv_of_mul_eq_one_left h
  simp only [cholB, mul_apply, Finset.univ_unique, Finset.sum_singleton, mdbar_apply, of_apply]
  exact congrArg (dbar f x v * ·) hi
end GlobalTheory.GradedLine
