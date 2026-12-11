-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_whole_stopped_law_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T20:03:38.210947+00:00
-- url     : https://prove2.me/submissions/89aca611-a00f-4fc5-93b1-156c6dc10724

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_whole_stopped_law_clean2
-- Original card          : Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_whole_stopped_law_clean
-- Original proof         : submission 5773baae-9eea-464b-a9bf-b3c36a7e07a4 by WillR (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of WillR.
--

import Theorems.hex_c5.hex_0b.Thm_Kyprianou_Ch10_ProgenyClock_unkill_exponent_zero_rate
import Theorems.hex_83.hex_0a.Thm_Kyprianou_Ch10_ProgenyClock_reflected_driver_two_sided_progeny_discounts_clean3
import Theorems.hex_96.hex_81.Thm_Kyprianou_Ch10_ProgenyClock_strict_lower_clock_measurable
import Theorems.hex_46.hex_85.Thm_Kyprianou_Ch10_Exercise102Repair_strict_upper_clock_measurable
import Theorems.hex_62.hex_14.Thm_Kyprianou_Ch10_ProgenyClock_stopped_progeny_ae_measurable_at_ae_measurable_clock
import Theorems.hex_29.hex_9e.Thm_Kyprianou_Ch10_ProgenyClock_population_exit_clocks_are_ae_measurable
import Theorems.hex_1e.hex_ea.Thm_Kyprianou_Ch10_ProgenyClock_stopped_encoded_law_transports_both_exit_rewards
import Theorems.hex_a3.hex_32.Thm_Kyprianou_Ch10_ProgenyClock_extended_progeny_discount_measurable
import Theorems.hex_3f.hex_93.Thm_Kyprianou_Ch10_LampertiRepair_encoded_stopped_path_lower_and_upper_observers
import Theorems.hex_83.hex_5b.Thm_Kyprianou_Ch10_ProgenyClock_driver_encoded_exit_observers
import Theorems.hex_47.hex_13.Thm_Kyprianou_Ch10_ProgenyClock_population_rewards_from_encoded_lifetime
import Theorems.hex_40.hex_47.Thm_Kyprianou_Ch10_ProgenyClock_joint_measurable_population_right_continuous_version
import Theorems.hex_9a.hex_5c.Thm_Kyprianou_Ch10_ProgenyClock_first_upper_crossing_has_finite_mass_without_killing
import Theorems.hex_87.hex_43.Thm_Kyprianou_Ch10_ProgenyClock_stopped_encoded_law_transfers_local_live_bounds
import Theorems.hex_e7.hex_5c.Thm_Kyprianou_Ch10_ProgenyClock_actual_encoded_population_upper_visible
import Theorems.hex_a6.hex_60.Thm_Kyprianou_Ch10_ProgenyClock_real_cadlag_driver_bounded_above_on_finite_interval
import Theorems.hex_ee.hex_28.Thm_Kyprianou_Ch10_LampertiRepair_raw_strict_negative_passage_from_encoded_rational_observer
import Theorems.hex_35.hex_a1.Thm_Kyprianou_Ch10_ProgenyClock_actual_encoded_reverse_population_ae_measurable
import Theorems.hex_9b.hex_3c.Thm_Kyprianou_Ch10_ProgenyClock_no_killing_exponent_forces_infinite_killing_time
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Monotone

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hRev : HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      ∃ (D : Type) (mD : MeasurableSpace D),
        letI : MeasurableSpace D := mD
        ∃ (X : Levy.PositiveJumpPaths D) (ζ : D → Mass), Measurable ζ ∧ Levy.HasLevyLaw X ∧
          HasKilledLaplaceExponent X ζ T ∧ ∀ x : Time, 0 < x →
            (Y.law x).map (fun w t => encodeKilled (lampertiReverse Y w t)) =
            (X.law (x : ℝ)).map (fun w t => encodeKilled
              (Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w))) :
    Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T := by
  intro hB hM hR hAbs hID hk hg x a q hx hxa W hc hW _
  obtain ⟨D,mD,hD⟩ := hRev hB hM hR hID
  letI : MeasurableSpace D := mD
  obtain ⟨X,ζ,hζ,hX,hLX,hLaw⟩ := hD
  let P := Y.law x
  let R := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := Y.probability x
  letI : IsProbabilityMeasure R := X.probability _
  let F (w : Ω) (t : Time) := encodeKilled (lampertiReverse Y w t)
  let L := Levy.firstStrictNegative X.path
  let G (w : D) (t : Time) := encodeKilled (Killing.atLifetime X.path L t w)
  have hζTop := Kyprianou.Ch10.ProgenyClock.no_killing_exponent_forces_infinite_killing_time X ζ T hζ hLX hk
  have hLaw' : P.map F = R.map G := by
    refine (hLaw x hx).trans (Measure.map_congr ?_)
    filter_upwards [hζTop (x : ℝ)] with w hw
    funext t
    simp [F,G,L,Killing.atLifetime,Killing.firstLifetime,hw]
  have hAbs₀ := (hAbs x).mono (fun _ hw a b hab => (hw a b hab).1)
  have hF : AEMeasurable F P := Kyprianou.Ch10.ProgenyClock.actual_encoded_reverse_population_ae_measurable Y hR x hAbs₀
  have hLm := Kyprianou.Ch10.LampertiRepair.raw_strict_negative_passage_from_encoded_rational_observer
    X.path X.coordinate_measurable hX.1
  have hGshape (w : D) (t : Time) : G w t = if (t : Mass) < L w then (X.path t w,0) else (0,1) := by
    by_cases h : (t : Mass) < L w <;> simp [G,Killing.atLifetime,encodeKilled,h]
  have hG : Measurable G := by
    apply measurable_pi_lambda
    intro t
    simp_rw [hGshape]
    exact ((X.coordinate_measurable t).prodMk measurable_const).piecewise
      (measurableSet_lt measurable_const hLm) measurable_const
  have hBndG : ∀ᵐ w ∂ R, ∀ n : ℕ, ∃ M : ℕ, ∀ t : Time,
      t ≤ (n : Time) → (G w t).2 = 0 → (G w t).1 ≤ (M : ℝ) := by
    refine Eventually.of_forall fun w n => ?_
    obtain ⟨M,hM⟩ := Kyprianou.Ch10.ProgenyClock.real_cadlag_driver_bounded_above_on_finite_interval (fun t => X.path t w)
      (fun t => X.leftLimit t w) (hX.1 w) (fun t ht => X.left_limit_correct w t ht) (n : Time)
    obtain ⟨m,hm⟩ := exists_nat_ge M
    refine ⟨m,fun t ht hz => ?_⟩
    rw [hGshape] at hz ⊢
    by_cases h : (t : Mass) < L w
    · rw [if_pos h]
      exact (hM t ht).trans hm
    · rw [if_neg h] at hz
      exact (one_ne_zero hz).elim
  have hGeom := Kyprianou.Ch10.ProgenyClock.actual_encoded_population_upper_visible Y hB hM hR T hID x hx hAbs₀
  have hVis : ∀ᵐ w ∂P, ∀ (m : ℕ) (t : Time) (b : Mass), (F w t).2 = 0 →
      (m : ℝ) < (F w t).1 → (t : Mass) < b →
      ∃ r : ℚ, (Real.toNNReal (r : ℝ) : Mass) < b ∧
        (F w (Real.toNNReal (r : ℝ))).2 = 0 ∧
        (m : ℝ) < (F w (Real.toNNReal (r : ℝ))).1 := by
    filter_upwards [hGeom] with w hw
    obtain ⟨_,_,hh⟩ := hw
    intro m t b
    simpa only [NNReal.coe_natCast] using hh (m : Time) t b
  have hBndF := Kyprianou.Ch10.ProgenyClock.stopped_encoded_law_transfers_local_live_bounds P R F G hF hG.aemeasurable hLaw' hBndG hVis
  have hStartY : ∀ᵐ w ∂P, Y.process 0 w = (x : Mass) :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
      (Y.measurable_coordinate 0) measurable_const)).mpr (Y.starts_at x)
  have hStartX : ∀ᵐ w ∂ R, X.path 0 w = (x : ℝ) :=
    (mem_ae_iff_prob_eq_one (X.coordinate_measurable 0 (measurableSet_singleton (x : ℝ)))).mpr
      (X.initial (x : ℝ))
  have hEvery : ∀ᵐ w ∂P, ∀ n : ℕ, x ≤ (n : Time) →
      ∀ τ : Time, upcross Y (n : Time) w = (τ : Mass) → Y.process τ w < ⊤ := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : x ≤ (n : Time)
    · exact (Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_without_killing
        Y T x (n : Time) hn hID hk hM hAbs).mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have hMassA := Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_without_killing Y T x a hxa hID hk hM hAbs
  obtain ⟨J,hJ,hJe⟩ := Kyprianou.Ch10.ProgenyClock.joint_measurable_population_right_continuous_version Y hR x
  let low (v : Time → ℝ × ℝ) := ⨅ r : ℚ, if (v (Real.toNNReal (r : ℝ))).2 ≠ 0 then
    (Real.toNNReal (r : ℝ) : Mass) else ⊤
  let upper (v : Time → ℝ × ℝ) := ⨅ r : ℚ, if (v (Real.toNNReal (r : ℝ))).2 = 0 ∧
    (a : ℝ) < (v (Real.toNNReal (r : ℝ))).1 then (Real.toNNReal (r : ℝ) : Mass) else ⊤
  have hYrew : ∀ᵐ w ∂P,
      (upcross Y a w < extinction Y w ↔ upper (F w) < low (F w)) ∧
      (w ∈ LowerProgenyExitV3 Y a ↔ low (F w) < upper (F w)) ∧
      (upcross Y a w < extinction Y w →
        discountedProgenyV3 Y q w (upcross Y a w) = extendedProgenyLaplace q (upper (F w))) ∧
      (w ∈ LowerProgenyExitV3 Y a →
        discountedProgenyV3 Y q w (extinction Y w) = extendedProgenyLaplace q (low (F w))) := by
    filter_upwards [hGeom,hBndF,hStartY,hR x,hAbs₀,hEvery,hMassA,hJe] with w hw hBound hy hRight ha hAll hMass hEq
    obtain ⟨l,hRay,hVis⟩ := hw
    have hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w) := by
      have Hj := hJ.comp (measurable_id.prodMk (measurable_const (a := w)))
      simpa only [Function.comp_def,id_eq,hEq] using Hj
    exact Kyprianou.Ch10.ProgenyClock.population_rewards_from_encoded_lifetime Y w x a q l hy hxa hPath hRight.1 ha hAll hMass hRay hBound (hVis a)
  have hXrew : ∀ᵐ w ∂ R,
      (firstAbove X (a : ℝ) w < firstBelow X 0 w ↔ upper (G w) < low (G w)) ∧
      (firstBelow X 0 w < firstAbove X (a : ℝ) w ↔ low (G w) < upper (G w)) ∧
      (firstAbove X (a : ℝ) w < firstBelow X 0 w →
        extendedProgenyLaplace q (firstAbove X (a : ℝ) w) = extendedProgenyLaplace q (upper (G w))) ∧
      (firstBelow X 0 w < firstAbove X (a : ℝ) w →
        extendedProgenyLaplace q (firstBelow X 0 w) = extendedProgenyLaplace q (low (G w))) := by
    filter_upwards [hStartX] with w hw
    obtain ⟨hLo,hLt,hGt,hUp⟩ := Kyprianou.Ch10.ProgenyClock.driver_encoded_exit_observers X w (a : ℝ) (NNReal.coe_pos.mpr (hx.trans_le hxa))
      (hw.symm ▸ x.coe_nonneg) (hw.symm ▸ NNReal.coe_le_coe.mpr hxa) (hX.1 w)
    change low (G w) = _ at hLo
    exact ⟨hLt.symm,hGt.symm,fun h => congrArg (extendedProgenyLaplace q) (hUp (hLt.mpr h)).symm,
      fun _ => congrArg (extendedProgenyLaplace q) hLo.symm⟩
  let YU := {w | upcross Y a w < extinction Y w}
  let YD := LowerProgenyExitV3 Y a
  let XU := {w | firstAbove X (a : ℝ) w < firstBelow X 0 w}
  let XD := {w | firstBelow X 0 w < firstAbove X (a : ℝ) w}
  obtain ⟨hl,hu,_,_⟩ := Kyprianou.Ch10.LampertiRepair.encoded_stopped_path_lower_and_upper_observers (a : ℝ)
  have hD := Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_measurable q
  obtain ⟨hUE,hLE⟩ := Kyprianou.Ch10.ProgenyClock.stopped_encoded_law_transports_both_exit_rewards P R F G hF hG.aemeasurable
    hLaw' low upper hl hu (extendedProgenyLaplace q) hD YU YD XU XD
      (fun w => discountedProgenyV3 Y q w (upcross Y a w))
      (fun w => discountedProgenyV3 Y q w (extinction Y w))
      (fun w => extendedProgenyLaplace q (firstAbove X (a : ℝ) w))
      (fun w => extendedProgenyLaplace q (firstBelow X 0 w)) hYrew hXrew
  obtain ⟨hUp,hExt⟩ := Kyprianou.Ch10.ProgenyClock.population_exit_clocks_are_ae_measurable Y hR hAbs x a
  have hIntExt := Kyprianou.Ch10.ProgenyClock.stopped_progeny_ae_measurable_at_ae_measurable_clock Y hR x _ hExt
  have hUpE : NullMeasurableSet YU P := nullMeasurableSet_lt hUp hExt
  have hLowE : NullMeasurableSet YD P :=
    (nullMeasurableSet_le hExt hUp).inter (nullMeasurableSet_lt hIntExt aemeasurable_const)
  have hU := Kyprianou.Ch10.Exercise102Repair.strict_upper_clock_measurable X hX (a : ℝ)
  have hL := Kyprianou.Ch10.ProgenyClock.strict_lower_clock_measurable X hX 0
  rw [lintegral_indicator₀ hUpE,lintegral_indicator (measurableSet_lt hU hL)] at hUE
  rw [lintegral_indicator₀ hLowE,lintegral_indicator (measurableSet_lt hL hU)] at hLE
  have hDriver := Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts_clean3 X T hX
    (Kyprianou.Ch10.ProgenyClock.unkill_exponent_zero_rate X ζ T hLX hζTop) hk hg x a q hx hxa W hW hc hU hL
  exact ⟨(congrArg ENNReal.toReal hUE).trans hDriver.1,
    (congrArg ENNReal.toReal hLE).trans hDriver.2⟩

