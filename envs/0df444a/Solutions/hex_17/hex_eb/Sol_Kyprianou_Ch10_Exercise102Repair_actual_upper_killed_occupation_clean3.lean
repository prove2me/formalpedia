-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:54:32.431837+00:00
-- url     : https://prove2.me/submissions/8749cca4-9769-4b07-ba3f-105419d2d057

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation_clean2
-- Original card          : Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation_clean
-- Original proof         : submission 1d3a11bb-b06c-47a4-85ec-d0d4a8381e48 by WillR (see the second-generation card)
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

import Theorems.hex_e2.hex_00.Thm_Kyprianou_Ch10_Exercise102Repair_continuous_zero_scale_matches_chapter_eight
import Theorems.hex_46.hex_85.Thm_Kyprianou_Ch10_Exercise102Repair_strict_upper_clock_measurable
import Theorems.hex_4b.hex_b9.Thm_Kyprianou_Ch10_Exercise102Repair_bounded_window_upper_killed_occupation
import Theorems.hex_7c.hex_85.Thm_Kyprianou_Ch10_Exercise102Repair_whole_upper_killed_occupation_of_bounded_windows
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_5c.hex_34.Thm_Kyprianou_Ch08_StageB_source_result8_7_v2
import Theorems.hex_43.hex_43.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_i_v2_clean
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_00.hex_c7.Thm_Kyprianou_Ch10_Exercise102Repair_actual_reflected_chapter_eight_model_clean3
import Theorems.hex_18.hex_f7.Thm_Kyprianou_Ch10_Exercise102Repair_mechanism_phi_zero_and_positive

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (x : Time) (hx : 0 < x)
    (W : Time → ℝ) (hW : IsZeroScaleFunction T W) (hc : Continuous W)
    (hWp : ∀ a : Time, 0 < a → 0 < W a)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (∫⁻ t : Time, (X.law (x : ℝ)) {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧
        X.path t w ∈ A} ∂positiveTimeLebesgue) =
      ∫⁻ y in A ∩ Ici (0 : ℝ), ENNReal.ofReal
        (W (Real.toNNReal y) - (if y < (x : ℝ) then 0 else W (Real.toNNReal (y-(x : ℝ))))) := by
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability (x : ℝ)
  obtain ⟨D,ψ,V,hZ,hψ,hV,hPar⟩ :=
    Kyprianou.Ch10.Exercise102Repair.actual_reflected_chapter_eight_model_clean3 X T hX hJ hL hk hg (x : ℝ)
  have hV0 := hV 0 le_rfl
  obtain ⟨hΦ,hpos⟩ := Kyprianou.Ch10.Exercise102Repair.mechanism_phi_zero_and_positive T hk hg hs ψ hPar hV0.1
  have he := Kyprianou.Ch10.Exercise102Repair.continuous_zero_scale_matches_chapter_eight T ψ (V 0) hPar hΦ hpos hV0 W hW hc
  have hVe (y : ℝ) : V 0 y = if y < 0 then 0 else W (Real.toNNReal y) := by
    split_ifs with h
    · exact hV0.2.1 y h
    · exact he y (le_of_not_gt h)
  have hVm : Measurable (V 0) := by
    rw [show V 0 = (fun y : ℝ => if y < 0 then 0 else W (Real.toNNReal y)) from funext hVe]
    exact Measurable.ite measurableSet_Iio measurable_const (hc.measurable.comp continuous_real_toNNReal.measurable)
  have hVp (a : ℝ) (ha : 0 < a) : 0 < V 0 a := by
    rw [he a ha.le]
    exact hWp _ (Real.toNNReal_pos.mpr ha)
  have hRatio :=
    (Kyprianou.Ch08.StageB.part_exercise8_5_i_v2_clean Ω P D ψ V hψ hV).2.2 0 (x : ℝ) le_rfl
  simp only [hΦ, neg_zero, zero_mul, Real.exp_zero] at hRatio
  have hBnd (t : Time) (w : Ω) : BddAbove ((fun r : Time => X.path r w) '' Icc 0 (t+1)) := by
    apply (Kyprianou.Ch09.McKean.compactAndDriftPathBounds (fun r => X.path r w) (hX.1 w) ?_).1 (t+1) |>.2
    intro s
    by_cases h : s = 0
    · subst s
      refine ⟨0,?_⟩
      simp [Set.Iio_eq_empty_iff.mpr isMin_bot,nhdsWithin_empty]
    · exact ⟨X.leftLimit s w,X.left_limit_correct w s (pos_iff_ne_zero.mpr h)⟩
  have hstart : ∀ᵐ w ∂P, X.path 0 w = (x : ℝ) :=
    (mem_ae_iff_prob_eq_one (X.coordinate_measurable 0 (measurableSet_singleton (x : ℝ)))).mpr (X.initial (x : ℝ))
  have hτ := Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX
  have hU := Kyprianou.Ch10.Exercise102Repair.strict_upper_clock_measurable X hX
  have hWin (R : ℝ) (hR : 0 ≤ R) :=
    Kyprianou.Ch10.Exercise102Repair.bounded_window_upper_killed_occupation P X D.X (x : ℝ) x.coe_nonneg
      hZ hstart hJ hτ hU hBnd (V 0) hVm hV0.2.2.1 hV0.2.2.2.2.1 hVp hRatio
      (fun a z ha hz hza B hB => by
        obtain ⟨U,hU,hU'⟩ := Kyprianou.Ch08.StageB.source_result8_7_v2 Ω P D ψ V hψ hV 0 a z le_rfl ha hz hza
        simpa [hU',IsIntervalKilledResolvent] using hU.2.2 B hB) A hA R hR
  have H := Kyprianou.Ch10.Exercise102Repair.whole_upper_killed_occupation_of_bounded_windows P X hJ hτ
    (fun y => ENNReal.ofReal (V 0 y - V 0 (y-(x : ℝ)))) A hA hWin
  rw [H]
  apply setLIntegral_congr_fun (hA.inter measurableSet_Ici)
  intro y hy
  change ENNReal.ofReal (V 0 y - V 0 (y-(x : ℝ))) = _
  change _ = ENNReal.ofReal (W (Real.toNNReal y) - (if y < (x : ℝ) then 0 else W (Real.toNNReal (y-(x : ℝ)))))
  rw [he y hy.2, hVe (y-(x : ℝ))]
  simp only [sub_neg]
