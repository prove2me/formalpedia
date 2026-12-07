-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.population_finite_barrier_from_progeny_exit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:24:32.607939+00:00
-- url     : https://prove2.me/submissions/0456f85e-c41d-423c-b2ad-07dd1512f532

import Theorems.hex_80.hex_bf.Thm_Kyprianou_Ch10_SupremumRepair_population_sup_le_iff_rational_barrier
import Theorems.hex_9f.hex_14.Thm_Kyprianou_Ch10_SupremumRepair_population_sup_exceeds_iff_strict_exit_before_extinction
import Theorems.hex_22.hex_fc.Thm_Kyprianou_Ch10_SupremumRepair_stopped_progeny_finite_at_finite_strict_upcross
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup upcross extinction)

open Kyprianou.Ch10.StageD (scaleZ extendedProgenyLaplace_zero_finite)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 discountedProgenyV3)
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (x a : Time) (W : Time → ℝ)
    (hR : HasCadlagPaths Y) (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (hWa : 0 < W a)
    (hLaw : (∫⁻ w in {w | upcross Y a w < extinction Y w},
        discountedProgenyV3 Y 0 w (upcross Y a w) ∂Y.law x).toReal =
        scaleZ 0 W (a-x) - W (a-x) * scaleZ 0 W a / W a) :
    (Y.law x {w | populationSup Y w ≤ (a : Mass)}).toReal = W (a-x) / W a := by
  let μ := Y.law x
  letI : IsProbabilityMeasure μ := Y.probability x
  let C : Set Ω := ⋂ q : ℚ, {w | Y.process (Real.toNNReal (q : ℝ)) w ≤ (a : Mass)}
  let E : Set Ω := {w | upcross Y a w < extinction Y w}
  have hC : MeasurableSet C := MeasurableSet.iInter fun _ =>
    measurableSet_le (Y.measurable_coordinate _) measurable_const
  have heq : {w | populationSup Y w ≤ (a : Mass)} =ᵐ[μ] C := by
    filter_upwards [hR x] with w hw
    exact propext ((Kyprianou.Ch10.SupremumRepair.population_sup_le_iff_rational_barrier Y w _ hw.1).trans
      (show w ∈ C ↔ _ from mem_iInter).symm)
  have he : E =ᵐ[μ] Cᶜ := by
    filter_upwards [hR x, hAbs x, heq] with w hr habs hc
    exact propext ((Kyprianou.Ch10.SupremumRepair.population_sup_exceeds_iff_strict_exit_before_extinction Y w a hr.1
      (fun s t hst => (habs s t hst).1)).symm.trans
      (not_le.symm.trans (not_congr (Iff.of_eq hc))))
  have hIntegral : (∫⁻ w in E, discountedProgenyV3 Y 0 w (upcross Y a w) ∂μ) = μ Cᶜ := by
    rw [Measure.restrict_congr_set he]
    calc
      _ = ∫⁻ _ in Cᶜ, (1 : Mass) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hC.compl] with w hw hc
        have hu := (Iff.of_eq hw).mpr hc
        exact extendedProgenyLaplace_zero_finite _ (Kyprianou.Ch10.SupremumRepair.stopped_progeny_finite_at_finite_strict_upcross Y w a (hu.trans_le le_top)).ne
      _ = _ := by simp
  change (∫⁻ w in E, discountedProgenyV3 Y 0 w (upcross Y a w) ∂μ).toReal = _ at hLaw
  rw [hIntegral] at hLaw
  change (μ {w | populationSup Y w ≤ (a : Mass)}).toReal = _
  rw [measure_congr heq]
  have hμC : μ C ≤ 1 := (measure_mono (subset_univ C)).trans_eq measure_univ
  rw [measure_compl hC (measure_ne_top μ C), measure_univ,
    ENNReal.toReal_sub_of_le hμC ENNReal.one_ne_top] at hLaw
  simp only [scaleZ, NNReal.coe_zero, zero_mul, add_zero, mul_one, ENNReal.toReal_one] at hLaw
  linarith

