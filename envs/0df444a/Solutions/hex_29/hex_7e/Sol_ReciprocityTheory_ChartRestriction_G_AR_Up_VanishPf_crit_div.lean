-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.VanishPf.crit_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:18:50.216043+00:00
-- url     : https://prove2.me/submissions/d907c8b9-9850-495c-826f-e96429ea8afd

import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Definitions.hex_08.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_VanishAtSStatementPf
import Theorems.hex_e3.hex_12.Thm_ReciprocityTheory_L2DbarEstimates_mvInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.VanishPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
  Filter Asymptotics
open scoped ENNReal
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.VanishPf
theorem _root_.solution {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z in ball (0 : V n) δ, ENNReal.ofReal (‖z‖ ^ (-2 * (n : ℝ))) = ⊤ := by
  have hmv : ¬ (∫⁻ y in ball (0 : V n) 1, ENNReal.ofReal ‖y‖ ^ (-2 * (n : ℝ)) < ⊤) :=
    fun h => lt_irrefl (n : ℝ) ((ReciprocityTheory.L2DbarEstimates.mvInt n hn (n : ℝ)).mp h)
  by_contra hfin
  apply hmv
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : ∀ᵐ y ∂(volume : Measure (V n)), y ≠ 0 := by
    have : (volume : Measure (V n)) {0} = 0 := measure_singleton 0
    exact measure_eq_zero_iff_ae_notMem.mp this
  have hp : -2 * (n : ℝ) ≤ 0 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have h1 : ∫⁻ y in ball (0 : V n) 1, ENNReal.ofReal ‖y‖ ^ (-2 * (n : ℝ)) =
      ∫⁻ y in ball (0 : V n) 1, ENNReal.ofReal (‖y‖ ^ (-2 * (n : ℝ))) := by
    refine lintegral_congr_ae ((ae_restrict_of_ae hne).mono fun y hy => ?_)
    exact ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hy)
  have h2 : ∫⁻ y in ball (0 : V n) 1, ENNReal.ofReal (‖y‖ ^ (-2 * (n : ℝ))) ≤
      (∫⁻ y in ball (0 : V n) δ, ENNReal.ofReal (‖y‖ ^ (-2 * (n : ℝ)))) +
        ∫⁻ y in ball (0 : V n) 1 \ ball (0 : V n) δ, ENNReal.ofReal (‖y‖ ^ (-2 * (n : ℝ))) := by
    have hsub : ball (0 : V n) 1 ⊆ ball (0 : V n) δ ∪ (ball (0 : V n) 1 \ ball (0 : V n) δ) := by
      intro y hy
      by_cases h : y ∈ ball (0 : V n) δ
      · exact Or.inl h
      · exact Or.inr ⟨hy, h⟩
    exact (lintegral_mono_set (μ := volume) (f := fun y : V n => ENNReal.ofReal (‖y‖ ^ (-2 * (n : ℝ)))) hsub).trans
      (lintegral_union_le (μ := volume) (fun y : V n => ENNReal.ofReal (‖y‖ ^ (-2 * (n : ℝ))))
        (ball (0 : V n) δ) (ball (0 : V n) 1 \ ball (0 : V n) δ))
  have h3 : ∫⁻ y in ball (0 : V n) 1 \ ball (0 : V n) δ, ENNReal.ofReal (‖y‖ ^ (-2 * (n : ℝ))) < ⊤ := by
    calc ∫⁻ y in ball (0 : V n) 1 \ ball (0 : V n) δ, ENNReal.ofReal (‖y‖ ^ (-2 * (n : ℝ)))
        ≤ ∫⁻ y in ball (0 : V n) 1 \ ball (0 : V n) δ, ENNReal.ofReal (δ ^ (-2 * (n : ℝ))) := by
          refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy => ?_
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hδ ?_ hp)
          have := hy.2
          rw [mem_ball, dist_zero_right, not_lt] at this
          exact this
      _ = ENNReal.ofReal (δ ^ (-2 * (n : ℝ))) * volume (ball (0 : V n) 1 \ ball (0 : V n) δ) :=
          setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)
  rw [h1]
  exact lt_of_le_of_lt h2 (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, h3⟩)
end ReciprocityTheory.ChartRestriction.G.AR.Up.VanishPf
