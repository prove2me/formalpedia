-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalScaleGlobalShape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:11:52.123527+00:00
-- url     : https://prove2.me/submissions/bd9b884a-64d0-4bdc-8670-15640bef1e4d

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set
noncomputable section

theorem solution (W : ℝ → ℝ) (h0 : ∀ x < 0, W x = 0) (hN : ∀ x ≥ 0, 0 ≤ W x)
    (hC : ContinuousOn W (Ici 0)) (hM : MonotoneOn W (Ici 0)) :
    Measurable W ∧ Monotone W ∧ ∀ x, 0 ≤ W x := by
  have hg : Continuous (fun y => W (max 0 y)) :=
    hC.comp_continuous (continuous_const.max continuous_id) (fun _ => mem_Ici.mpr (le_max_left _ _))
  have hf : W = fun y => if 0 ≤ y then W (max 0 y) else 0 := by
    funext y
    by_cases h : 0 ≤ y
    · simp [h,max_eq_right h]
    · simp [h,h0 y (lt_of_not_ge h)]
  have hN' (y : ℝ) : 0 ≤ W y := by
    by_cases h : 0 ≤ y
    · exact hN y h
    · rw [h0 y (lt_of_not_ge h)]
  refine ⟨hf ▸ hg.measurable.ite measurableSet_Ici measurable_const,?_,hN'⟩
  intro i j hij
  by_cases hj : j < 0
  · rw [h0 i (hij.trans_lt hj),h0 j hj]
  by_cases hi : i < 0
  · rw [h0 i hi]
    exact hN' j
  exact hM (mem_Ici.mpr (le_of_not_gt hi)) (mem_Ici.mpr (le_of_not_gt hj)) hij
