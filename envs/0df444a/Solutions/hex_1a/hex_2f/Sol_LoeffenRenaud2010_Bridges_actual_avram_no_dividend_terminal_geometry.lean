-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_no_dividend_terminal_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:48:35.242866+00:00
-- url     : https://prove2.me/submissions/5c245f5c-61a2-4381-b0bc-02a6404ba81f

import Theorems.hex_c4.hex_41.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_clock_measurable
import Theorems.hex_df.hex_01.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_reserve_nonpositive
import Theorems.hex_37.hex_97.Thm_LoeffenRenaud2010_Bridges_no_dividend_ruin_is_chapter_eight_lower_clock
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (hx : 0 ≤ x) :
    LoeffenRenaud2010.admissible X x (fun _ _ => 0) ∧
    Measurable (LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0)) ∧
    (∀ w, ruinTime X x (fun _ _ => 0) w ≠ ⊤ →
       LoeffenRenaud2010.terminalSurplus X x (fun _ _ => 0) w ≤ 0) ∧
    (∀ w, ruinTime X x (fun _ _ => 0) w = 0 →
       LoeffenRenaud2010.terminalSurplus X x (fun _ _ => 0) w = 0) := by
  let D : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  let T (w : Ω) : ℝ≥0∞ := ruinTime X x D w
  have hR (t : ℝ≥0) (w : Ω) : rightLimit D t w = 0 := by
    letI : Nonempty (Ioi t) := ⟨⟨t + 1, by simp⟩⟩
    simp [rightLimit,D]
  have hxT (w : Ω) : T w = Kyprianou.Ch08.tauMinus X.X (-x) w :=
    LoeffenRenaud2010.Bridges.no_dividend_ruin_is_chapter_eight_lower_clock X x hx w
  have hmT : Measurable T := by
    rw [show T = (fun w => (Kyprianou.Ch08.tauMinus X.X (-x) w : ℝ≥0∞)) from funext hxT]
    exact LoeffenRenaud2010.Bridges.actual_avram_lower_exit_clock_measurable X (-x)
  have hf : Measurable (fun z : ℝ≥0 × Ω => X.X z.1 z.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.X
      (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hTs (w : Ω) : LoeffenRenaud2010.terminalSurplus X x D w =
      x + X.X (T w).toNNReal w := by simp [LoeffenRenaud2010.terminalSurplus,hR,T]
  have hneg (w : Ω) (ht : T w ≠ ⊤) : LoeffenRenaud2010.terminalSurplus X x D w ≤ 0 := by
    rw [hTs]
    exact LoeffenRenaud2010.Bridges.actual_avram_lower_exit_reserve_nonpositive X x w _
      ((hxT w).symm.trans (ENNReal.coe_toNNReal ht).symm)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_,hneg,?_⟩
  · exact ⟨fun _ => rfl, fun _ _ _ _ => le_rfl, fun _ _ => continuousWithinAt_const,
      fun _ => measurable_const⟩
  · intro w t ht
    rw [hR]
    simp only [riskProcess,sub_zero]
    rcases ht with rfl | ht
    · simpa [X.X_zero] using hx
    · by_contra! h
      have hh : T w ≤ (t : ℝ≥0∞) := by
        unfold T ruinTime
        exact (iInf_le _ t).trans (iInf_le _ (show riskProcess X x D t w < 0 from by simpa [riskProcess,D] using h))
      exact (not_lt_of_ge hh) ht
  · intro w t h ht
    exact hR t w
  · change Measurable (fun w => if T w = ⊤ then 0 else
        Real.exp (-q*(T w).toReal) * (0 + 1 * LoeffenRenaud2010.terminalSurplus X x D w))
    simp_rw [hTs,one_mul,zero_add]
    exact Measurable.ite (hmT (measurableSet_singleton _)) measurable_const
      ((Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hmT).const_mul (-q))).mul
        ((hf.comp ((ENNReal.measurable_toNNReal.comp hmT).prodMk measurable_id)).const_add x))
  · intro w ht
    have hh : T w = 0 := ht
    have H := hneg w (by simp [hh])
    have HH : LoeffenRenaud2010.terminalSurplus X x D w = x := by
      simp [hTs,hh,X.X_zero]
    linarith
