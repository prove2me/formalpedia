-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.conditioned_lamperti_forward_law_from_original
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:19:01.107574+00:00
-- url     : https://prove2.me/submissions/2e323e19-9cf5-43f0-ba9a-ba32b0c36896

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Theorems.hex_5c.hex_f0.Thm_Kyprianou_Ch10_Bridges_levy_global_joint_measurability
import Theorems.hex_9e.hex_86.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_measurable
import Theorems.hex_63.hex_e9.Thm_Kyprianou_Ch10_Bridges_path_law_from_positive_prefixes
import Theorems.hex_3b.hex_94.Thm_Kyprianou_Ch10_Bridges_conditioned_lamperti_prefix_transfer

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity IsPopulationConditioning populationDensity)
set_option autoImplicit false

theorem solution
    {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    (X : Levy.PositiveJumpPaths ΩX) (hX : Levy.HasLevyLaw X) (Y : CSBPRaw ΩY)
    (x : Time) (Q : Measure ΩX) [IsProbabilityMeasure Q]
    (hD : ∀ (r : Time) (E : Set ΩX), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ))
    (C : Conditioning.CandidateLaw ΩY)
    (hCY : IsPopulationConditioning Y 0 x C) (hQY : Conditioning.HasConditionedProbability C)
    (hm : Measurable (fun w : ΩX => fun t : Time => lampertiForward X (fun _ => ⊤) w t))
    (hLaw : (X.law (x : ℝ)).map (fun w : ΩX => fun t : Time => lampertiForward X (fun _ => ⊤) w t) =
      (Y.law x).map (fun w : ΩY => fun t : Time => Y.process t w)) :
    Q.map (fun w : ΩX => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) =
    C.tilted.map (fun w : ΩY => fun t : Time => Y.process t w) := by
  let F (w : ΩX) (t : Time) := lampertiForward X (fun _ => ⊤) w t
  let YP (w : ΩY) (t : Time) := Y.process t w
  let XP (w : ΩX) (t : Time) :=
    ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)
  have hF : Measurable F := hm
  have hY : Measurable YP := measurable_pi_lambda _ Y.measurable_coordinate
  have hJ := levy_global_joint_measurability X hX
  have hX' : Measurable XP := measurable_pi_lambda _ (fun t =>
    ENNReal.measurable_ofReal.comp (hJ.comp
      ((ENNReal.measurable_toNNReal.comp (reciprocal_inverse_measurable X hX (t : Mass))).prodMk measurable_id)))
  letI : IsProbabilityMeasure C.tilted := ⟨hQY⟩
  letI : IsProbabilityMeasure (Q.map XP) := Measure.isProbabilityMeasure_map hX'.aemeasurable
  letI : IsProbabilityMeasure (C.tilted.map YP) := Measure.isProbabilityMeasure_map hY.aemeasurable
  apply path_law_from_positive_prefixes (Q.map XP) (C.tilted.map YP)
  intro t ht
  let p (z : Time → Mass) (s : {s : Time // s ≤ t}) := z s.1
  have hp : Measurable p := measurable_pi_lambda _ (fun s => measurable_pi_apply s.1)
  have hInit : (X.law (x : ℝ)).map (p ∘ F) = (Y.law x).map (p ∘ YP) := by
    rw [← Measure.map_map hp hF, ← Measure.map_map hp hY]
    exact congrArg (Measure.map p) hLaw
  change (Q.map XP).map p = (C.tilted.map YP).map p
  rw [Measure.map_map hp hX', Measure.map_map hp hY]
  exact conditioned_lamperti_prefix_transfer X hX Y x t ht Q hD C hCY hQY (hp.comp hF) hInit
