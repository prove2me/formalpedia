-- Prove2me | solution 1 for SingularityLab.Geometry.c2_smoothTransition_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:21:16.740154+00:00
-- url     : https://prove2.me/submissions/cc1322bb-95fd-433a-84c2-770a3caaf119

import Mathlib


section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set Filter Topology

/-- The derivative of the genuine smooth transition is globally bounded.
Outside a fixed compact set the FUNCTION GERM is constant, not just its value. -/
private theorem __p2m_sourceProof_7ef4bf2ed6408db8 :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn
  let C : ℝ := max C₀ 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 2
  · have hb : |deriv Real.smoothTransition t| ≤ C₀ := by
      simpa only [Real.norm_eq_abs] using hC₀ t ht
    exact hb.trans (le_max_left _ _)
  · have hconstant : Real.smoothTransition =ᶠ[𝓝 t] (fun _ : ℝ => if t < 0 then 0 else 1) := by
      rcases lt_or_ge t 0 with hneg | hnonneg
      · filter_upwards [eventually_lt_nhds hneg] with s hs
        simp only [if_pos hneg]
        exact Real.smoothTransition.zero_of_nonpos hs.le
      · have hpos : 1 < t := by
          simp only [mem_Icc, not_and_or, not_le] at ht
          rcases ht with ht | ht <;> linarith
        filter_upwards [eventually_gt_nhds hpos] with s hs
        simp only [if_neg (not_lt.mpr hnonneg)]
        exact Real.smoothTransition.one_of_one_le hs.le
    rw [hconstant.deriv_eq, deriv_const]
    simpa only [abs_zero] using (le_max_right C₀ (1 : ℝ)).trans' zero_le_one



end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.__p2m_sourceProof_7ef4bf2ed6408db8) := @SingularityLab.Geometry.__p2m_sourceProof_7ef4bf2ed6408db8
