-- Prove2me | solution 1 for UnitaryProducts.Prose.chord_cube_antiderivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:55.127044+00:00
-- url     : https://prove2.me/submissions/6ff6e4af-cec7-4f01-9905-be8d179e9648

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (v : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ v / (Real.cos (w / 4) ^ 2 *
        Real.sqrt (Real.cos (w / 4) ^ 2 + Real.sin (w / 4) ^ 2 * v ^ 2)))
      (1 / Real.sqrt (Real.cos (w / 4) ^ 2 + Real.sin (w / 4) ^ 2 * v ^ 2) ^ 3) v := by
  let A := Real.cos (w / 4) ^ 2
  let B := Real.sin (w / 4) ^ 2
  let q : ℝ → ℝ := fun v ↦ A + B * v ^ 2
  have hA : 0 < A := sq_pos_of_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩)
  have hq : 0 < q v := add_pos_of_pos_of_nonneg hA (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hs : 0 < Real.sqrt (q v) := Real.sqrt_pos.mpr hq
  have hd : HasDerivAt q (B * (2 * v)) v := by
    refine ((((hasDerivAt_id v).pow 2).const_mul B).const_add A).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    simp
  have h := (hasDerivAt_id v).div ((hd.sqrt hq.ne').const_mul A) (by positivity)
  change HasDerivAt (fun v ↦ v / (A * Real.sqrt (q v))) (1 / Real.sqrt (q v) ^ 3) v
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have he := Real.sq_sqrt hq.le
  simp only [id_eq]; field_simp [hA.ne', hs.ne']
  ring_nf; rw [he]
  dsimp [q]; ring
end UnitaryProducts.Prose
