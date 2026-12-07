-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_observed_raw_future_and_killing_product
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:50:16.185493+00:00
-- url     : https://prove2.me/submissions/b7969efb-003a-45b6-9698-a37cba0278e6

import Theorems.hex_99.hex_c8.Thm_Kyprianou_Ch10_LampertiRepair_actual_finite_observed_raw_future_product
import Theorems.hex_9e.hex_e0.Thm_Kyprianou_Ch10_LampertiRepair_restricted_observation_retains_independent_external_law
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω S : Type} [m : MeasurableSpace Ω] [MeasurableSpace S]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (x : ℝ) (u : Mass) (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (hθ : IsStoppingTime F.rightCont (fun w => Clock.inverse (Clock.reciprocal X.path w) u))
    (B : Set Ω) (H : Ω → S) (hB : MeasurableSet[hθ.measurableSpace] B)
    (hH : Measurable[hθ.measurableSpace] H) :
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    let V := fun w t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w
    let P := X.law x
    let Q := P.map (fun w t => X.path 0 w - X.path t w)
    let R := P.restrict (B ∩ {w | θ w ≠ ⊤})
    R.map (fun w => ((H w,V w), kill w)) =
       ((R.map H).prod Q).prod (P.map kill) := by
  let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
  let V := fun w t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w
  let P := X.law x
  let Q := P.map (fun w t => X.path 0 w - X.path t w)
  let D := B ∩ {w | θ w ≠ ⊤}
  let R := P.restrict D
  let Y := fun w t => X.path t w
  let N := MeasurableSpace.comap Y inferInstance
  letI : MeasurableSpace Ω := m
  have hN : N ≤ m := measurable_iff_comap_le.1 (measurable_pi_lambda _ X.coordinate_measurable)
  have hFN (r : Time) : F r ≤ N := by
    rw [hF]
    change MeasurableSpace.comap (fun w (t : {t : Time // t ≤ r}) => X.path t.1 w) _ ≤ N
    exact measurable_iff_comap_le.1
      ((measurable_pi_lambda _ (fun t : {t : Time // t ≤ r} => measurable_pi_apply t.1)).comp
        (Measurable.of_comap_le (show MeasurableSpace.comap Y inferInstance ≤ N from le_rfl)))
  have hRN (r : Time) : F.rightCont r ≤ N := by
    rw [F.rightCont_eq]
    exact (iInf₂_le (r+1) (by simp : r < r+1)).trans (hFN (r+1))
  have hσN : hθ.measurableSpace ≤ N := hθ.measurableSpace_le'.trans (iSup_le hRN)
  have htN : Measurable[N] θ := hθ.measurable.mono hσN le_rfl
  have hHN : Measurable[N] H := hH.mono hσN le_rfl
  have hDN : MeasurableSet[N] D :=
    (hσN _ hB).inter ((measurableSet_singleton (⊤ : Mass)).preimage htN).compl
  have hcN (r : Time) : Measurable[N] (X.path r) :=
    Measurable.of_comap_le (MeasurableSpace.comap_le_comap_pi (g := fun r w => X.path r w) r)
  have hjN : @Measurable (Time × Ω) ℝ ((inferInstance : MeasurableSpace Time).prod N) _ (fun z => X.path z.1 z.2) :=
    @AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Ω N X.path hcN (fun w r => hX.1 w r)
  have hτ : Measurable[N] (fun w => (θ w).toNNReal) := ENNReal.measurable_toNNReal.comp htN
  have hVN : Measurable[N] V := by
    refine @measurable_pi_lambda Ω Time (fun _ => ℝ) N _ _ (fun t => ?_)
    exact (hjN.comp (hτ.prodMk measurable_id)).sub (hjN.comp ((hτ.add_const t).prodMk measurable_id))
  letI : IsProbabilityMeasure P := X.probability x
  have hJoint : R.map (fun w => ((H w,V w),kill w)) =
      (R.map (fun w => (H w,V w))).prod (P.map kill) :=
    Kyprianou.Ch10.LampertiRepair.restricted_observation_retains_independent_external_law N P hN D (fun w => (H w,V w)) kill hDN (hHN.prodMk hVN) hM (hI x).symm
  have hRaw : R.map (fun w => (H w,V w)) = (R.map H).prod Q :=
    Kyprianou.Ch10.LampertiRepair.actual_finite_observed_raw_future_product X T kill x u F hF hX hM hI hE hK hθ B H hB hH
  exact hJoint.trans (congrArg (fun M : Measure (S × (Time → ℝ)) => M.prod (P.map kill)) hRaw)
