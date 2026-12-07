-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_common_driver_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:22:01.313278+00:00
-- url     : https://prove2.me/submissions/7c12d9c2-02c2-4976-9fb2-1b20466c6c27

import Theorems.hex_b6.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_original_reciprocal_inverse_is_stopping_time
import Theorems.hex_d1.hex_b8.Thm_Kyprianou_Ch10_LampertiRepair_strict_negative_is_stopping_in_original_right_history
import Theorems.hex_ec.hex_6f.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_exponential_right_continuous
import Theorems.hex_c5.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_nonnegative_right_continuous_martingale_in_right_history
import Theorems.hex_ed.hex_0e.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_levy_normalized_exponential_martingale
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (q : Time) :
    let V (t : Time) (w : Ω) : ℝ × ℝ :=
      (X.path t w, if (t : Mass) < kill w then (0 : ℝ) else 1)
    let L (t : Time) (w : Ω) : ℝ :=
      if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
    ∃ F : Filtration Time m,
      (∀ s, F s = MeasurableSpace.comap
        (fun w (r : {a : Time // a ≤ s}) => V r.1 w) inferInstance) ∧
      (∀ t, Integrable (L t) (X.law x)) ∧
      Martingale (fun (t : Time) w => Real.exp (-((t : ℝ)*Mechanism.psi T q)) * L t w) F.rightCont (X.law x) ∧
      IsStoppingTime F.rightCont (Levy.firstStrictNegative X.path) ∧
      IsStoppingTime F.rightCont kill ∧
      ∀ u : Mass, IsStoppingTime F.rightCont (fun w => Clock.inverse (Clock.reciprocal X.path w) u) := by
  let V (t : Time) (w : Ω) : ℝ × ℝ :=
    (X.path t w, if (t : Mass) < kill w then (0 : ℝ) else 1)
  let L (t : Time) (w : Ω) : ℝ :=
    if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
  let M := fun (t : Time) w => Real.exp (-((t : ℝ)*Mechanism.psi T q)) * L t w
  let P := X.law x
  letI : IsProbabilityMeasure P := X.probability x
  obtain ⟨F,hF,hInt,hMart⟩ := Kyprianou.Ch10.LampertiRepair.actual_killed_levy_normalized_exponential_martingale X hX T kill hM hI hK x hExp q
  have hMr : Martingale M F.rightCont P := by
    refine Kyprianou.Ch10.LampertiRepair.nonnegative_right_continuous_martingale_in_right_history P F M hMart (fun t w => ?_) (fun w t => ?_)
    · exact mul_nonneg (Real.exp_nonneg _) (by unfold L; split_ifs <;> positivity)
    · exact Kyprianou.Ch10.LampertiRepair.actual_killed_exponential_right_continuous X.path (fun w r => hX.1 w r) kill q (Mechanism.psi T q) w t
  have hObs (r s : Time) (hrs : r ≤ s) : Measurable[F s] (V r) := by
    rw [hF]
    exact Measurable.of_comap_le
      (MeasurableSpace.comap_le_comap_pi
        (g := fun a : {a : Time // a ≤ s} => V a.1) ⟨r,hrs⟩)
  have hRaw (r s : Time) (hrs : r ≤ s) : Measurable[F s] (X.path r) :=
    measurable_fst.comp (hObs r s hrs)
  have hNat (s : Time) : levyNaturalPast X s ≤ F s := by
    apply measurable_iff_comap_le.1
    exact @measurable_pi_lambda Ω _ (fun _ => ℝ) (F s) _
      (fun w (r : {a : Time // a ≤ s}) => X.path r.1 w) (fun r => hRaw r.1 s r.2)
  have hk : IsStoppingTime F kill := by
    intro s
    change MeasurableSet[F s] {w | kill w ≤ (s : Mass)}
    have hh : {w | kill w ≤ (s : Mass)} = (V s) ⁻¹' (Prod.snd ⁻¹' ({1} : Set ℝ)) := by
      ext w
      by_cases hw : (s : Mass) < kill w <;> simp [V,hw,not_le.mpr,not_lt.mp]
    rw [hh]
    exact (hObs s s le_rfl) (measurable_snd (measurableSet_singleton _))
  exact ⟨F,hF,hInt,hMr,Kyprianou.Ch10.LampertiRepair.strict_negative_is_stopping_in_original_right_history X hX F hRaw,(fun s => F.le_rightCont s _ (hk s)),
    fun u => Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_is_stopping_time X hX u F hNat⟩
