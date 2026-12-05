-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.immediate_strict_up_at_finite_stop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:38:07.451539+00:00
-- url     : https://prove2.me/submissions/e1949d02-5426-411a-9d3b-233e2964a915

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_ff.hex_88.Thm_Kyprianou_Ch08_StageB_finite_stop_whole_future_path_law
import Theorems.hex_6a.hex_03.Thm_Kyprianou_Ch08_StageB_raw_measurable_immediate_strict_up

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch03 Kyprianou.Ch06 Kyprianou.Ch08.StageB

/-- Immediate upward regularity transfers to each finite stopping time,
with all small-time horizons quantified on one conull event. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsLevyProcess B P) (hNat : IsCompletedNaturalFiltration P B F)
    (hM : ∀ t, Measurable (B t))
    (hCont : ∀ w, Continuous (fun t => B t w))
    (hReg : P {w | firstEntranceTime B 0 (Ioi 0) w = 0} = 1)
    (τ : Ω → ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (S : Set ℝ≥0) (hS : S.Countable) (hD : Dense S) :
    ∀ᵐ w ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ u : ℝ≥0,
      0 < u ∧ u < ε ∧ B (τ w + u) w > B (τ w) w := by
  obtain ⟨A, hA, hAchar⟩ := raw_measurable_immediate_strict_up S hS hD
  let X (w : Ω) (t : ℝ≥0) := B t w
  let Y (w : Ω) (t : ℝ≥0) := B (τ w + t) w - B (τ w) w
  have hX : Measurable X := measurable_pi_lambda _ hM
  obtain ⟨hY, hLaw⟩ := finite_stop_whole_future_path_law P F B hB hNat hM hCont τ hτ
  have hSub : {w | firstEntranceTime B 0 (Ioi 0) w = 0} ⊆ X ⁻¹' A := by
    intro w hw
    apply (hAchar (X w) (hCont w)).2
    intro ε hε
    have hr : firstEntranceTime B 0 (Ioi 0) w < (ε : WithTop ℝ≥0) := by
      rw [show firstEntranceTime B 0 (Ioi 0) w = 0 from hw]
      exact_mod_cast hε
    unfold firstEntranceTime at hr
    obtain ⟨r, ⟨u, hu, rfl⟩, huε⟩ := sInf_lt_iff.mp hr
    exact ⟨u, hu.1, WithTop.coe_lt_coe.mp huε, by simpa [X] using hu.2⟩
  have hMass : P (X ⁻¹' A) = 1 := by
    refine le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) ?_
    rw [← hReg]
    exact measure_mono hSub
  have hMassY : P (Y ⁻¹' A) = 1 := by
    rw [← Measure.map_apply hY hA]
    change (P.map Y) A = _
    rw [show P.map Y = P.map X from hLaw, Measure.map_apply hX hA, hMass]
  have hAe : ∀ᵐ w ∂P, Y w ∈ A :=
    (mem_ae_iff_prob_eq_one (hA.preimage hY)).2 hMassY
  filter_upwards [hAe] with w hw
  have hYC : Continuous (Y w) :=
    ((hCont w).comp (continuous_const.add continuous_id)).sub continuous_const
  intro ε hε
  obtain ⟨u, hu, huε, hpos⟩ := (hAchar (Y w) hYC).1 hw ε hε
  exact ⟨u, hu, huε, sub_pos.mp hpos⟩
