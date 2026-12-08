-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_finite_mean_positive_greatest_root
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:57:13.031493+00:00
-- url     : https://prove2.me/submissions/87e1464e-282b-44b8-90f1-00ac5c494ddf

import Theorems.hex_3c.hex_7f.Thm_LoeffenRenaud2010_Bridges_convex_positive_greatest_root
import Theorems.hex_81.hex_31.Thm_LoeffenRenaud2010_Bridges_finite_mean_avram_psi_right_derivative
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q : ℝ) (hq : 0 < q)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    ∃ φ : ℝ, 0 < φ ∧ IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ := by
  apply LoeffenRenaud2010.Bridges.convex_positive_greatest_root X.ψ q hq
    (by simp [SpectrallyNegativeLevy.ψ,laplaceExponent])
    (LoeffenRenaud2010.Bridges.finite_mean_avram_psi_right_derivative X hmean).continuousWithinAt
    (AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative X)
  have H : ∃ t : ℝ, 0 ≤ t ∧ ∀ θ : ℝ, t ≤ θ → q < X.ψ θ := by
    by_cases h : X.BoundedVariation
    · have hd : 0 < X.drift := lt_of_not_ge (fun hl => hX ⟨h,Or.inl hl⟩)
      exact AvramDividend.Classical.p2m81_bv_driftpos_eventual_psi_above_no_standing_public X q hq hd h
    · exact AvramDividend.Classical.chat04_psi_eventually_gt_of_unbounded_variation X q hq h
  obtain ⟨t, ht, hψ⟩ := H
  exact ⟨t, ht, hψ t le_rfl⟩
