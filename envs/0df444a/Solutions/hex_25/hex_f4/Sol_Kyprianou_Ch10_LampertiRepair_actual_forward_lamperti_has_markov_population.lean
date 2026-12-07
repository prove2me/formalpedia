-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_has_markov_population
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:50:28.961584+00:00
-- url     : https://prove2.me/submissions/512a02a7-08b3-4cfd-8931-ecb866bef22f

import Theorems.hex_2b.hex_db.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_markov_transfers_to_csbp_raw
import Theorems.hex_8c.hex_06.Thm_Kyprianou_Ch10_Bridges_forward_lamperti_raw_population_on_original_space
import Theorems.hex_14.hex_de.Thm_Kyprianou_Ch10_LampertiRepair_generic_forward_lamperti_measurable
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hE : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) kill T.killing) :
    ∃ Y : CSBPRaw Ω,
      HasPathMarkov Y ∧
      (∀ x : Time, Y.law x = X.law (x : ℝ)) ∧
      (∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ),
        ∀ t : Time, Y.process t w = lampertiForward X kill w t) ∧
      (∀ᵐ w ∂Y.law 0, ∀ t : Time, Y.process t w = 0) := by
  have hEval : Measurable (fun p : Time × Ω => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path X.coordinate_measurable (fun w r => hX.1 w r)
  have hYObs : Measurable (fun w t => lampertiForward X kill w t) :=
    measurable_pi_lambda _ fun t => Kyprianou.Ch10.LampertiRepair.generic_forward_lamperti_measurable X.path X.coordinate_measurable
      (fun w r => hX.1 w r) kill hM t
  obtain ⟨Y,hLaw,hPath,hZero0⟩ :=
    Kyprianou.Ch10.Bridges.forward_lamperti_raw_population_on_original_space X hX kill hM T.killing hE hEval hYObs
  obtain ⟨hMono,hLe,_⟩ := Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X
  let F : Filtration Time m := ⟨levyNaturalPast X,hMono,hLe⟩
  have hZero : ∀ᵐ w ∂Y.law 0, ∀ t : Time, Y.process t w = 0 := by
    rw [hLaw 0]
    change ∀ᵐ w ∂X.law 0, ∀ t : Time, Y.process t w = 0
    letI := X.probability 0
    have H : ∀ᵐ w ∂X.law 0, X.path 0 w = 0 :=
      (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (X.coordinate_measurable 0) measurable_const)).2 (X.initial 0)
    filter_upwards [H] with w hw t
    exact hZero0 t w hw.le
  exact ⟨Y,Kyprianou.Ch10.LampertiRepair.actual_forward_markov_transfers_to_csbp_raw X T kill F (fun _ => rfl) hX hM hI hE hK Y hLaw hPath hZero,hLaw,hPath,hZero⟩
