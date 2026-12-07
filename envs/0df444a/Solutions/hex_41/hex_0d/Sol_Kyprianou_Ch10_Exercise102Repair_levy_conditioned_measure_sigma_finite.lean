-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.levy_conditioned_measure_sigma_finite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:47:12.190852+00:00
-- url     : https://prove2.me/submissions/be912505-6a95-49f3-9846-3ffedcffa3ff

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsLevyConditioning X x C) : SigmaFinite C.tilted := by
  let A (n : ℕ) := {w : Ω | X.path 1 w ≤ (n : ℝ)}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le (X.coordinate_measurable 1) measurable_const
  have hF (n : ℕ) : MeasurableSet[C.filtration 1] (A n) := by
    rw [hC.2.1 1]
    exact (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.2 1 1 le_rfl measurableSet_Iic
  have hQ (n : ℕ) : C.tilted (A n) < ⊤ := by
    let P := X.law (x : ℝ)
    letI : IsProbabilityMeasure P := X.probability (x : ℝ)
    rw [hC.2.2 1 (A n) zero_lt_one (hF n)]
    change (∫⁻ w in A n, (if (1 : Mass) < Levy.firstStrictNegative X.path w
      then ENNReal.ofReal (X.path 1 w / (x : ℝ)) else 0) ∂P) < ⊤
    have H := ae_restrict_mem (μ := P) (hA n)
    have Hle : (∫⁻ w in A n, (if (1 : Mass) < Levy.firstStrictNegative X.path w
        then ENNReal.ofReal (X.path 1 w / (x : ℝ)) else 0) ∂P)
        ≤ ∫⁻ _ in A n, ENNReal.ofReal ((n : ℝ) / (x : ℝ)) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [H] with w hw
      split_ifs
      · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hw x.coe_nonneg)
      · exact zero_le
    apply Hle.trans_lt
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _)
  have hU : (⋃ n, A n) = univ := by
    refine eq_univ_of_forall (fun w => ?_)
    obtain ⟨n,hn⟩ := exists_nat_ge (X.path 1 w)
    exact mem_iUnion.mpr ⟨n,hn⟩
  exact ⟨⟨⟨A,fun _ => trivial,hQ,hU⟩⟩⟩
