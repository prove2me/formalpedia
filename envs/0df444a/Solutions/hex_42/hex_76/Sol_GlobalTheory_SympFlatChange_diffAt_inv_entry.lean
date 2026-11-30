-- Prove2me | solution 1 for GlobalTheory.SympFlatChange.diffAt_inv_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:37:38.206585+00:00
-- url     : https://prove2.me/submissions/5314b1d4-670b-4222-9599-3cc0cbc15cd4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_SympFlatChange_diffAt_det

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
noncomputable section
open GlobalTheory GlobalTheory.SympFlatChange
namespace GlobalTheory.SympFlatChange
theorem _root_.solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : Type*}
    [Fintype n] [DecidableEq n] {A : F → Matrix n n ℝ} {x : F}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (hx : (A x).det ≠ 0) (i j : n) :
    DifferentiableAt ℝ (fun y => (A y)⁻¹ i j) x := by
  have hadj : DifferentiableAt ℝ (fun y => (A y).adjugate i j) x := by
    simp only [adjugate_apply]
    refine diffAt_det fun k l => ?_
    simp only [updateRow_apply]
    split_ifs
    · fun_prop
    · exact h k l
  have hd := diffAt_det h
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hd.inv hx).mul hadj
end GlobalTheory.SympFlatChange
