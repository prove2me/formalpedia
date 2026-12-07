-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_live_future_kernel_product
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:18:28.187506+00:00
-- url     : https://prove2.me/submissions/9ed5845a-eae1-48c1-a33c-3f64bfd5203a

import Theorems.hex_6e.hex_47.Thm_Kyprianou_Ch10_LampertiRepair_stopped_triple_product_uses_actual_live_marginal
import Theorems.hex_f0.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_stopped_path_law_lifts_to_observed_subtype
import Theorems.hex_b8.hex_89.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_residual_clock_joint_law
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Process.Stopping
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
    (hH : Measurable[hθ.measurableSpace] H)
    (shiftRight : ∀ (w : Ω) (a r : Time),
      ContinuousWithinAt (fun t => X.path a w - X.path (a+t) w) (Ici r) r) :
    let C := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    let V (w : Ω) : C := ⟨fun t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w,
      shiftRight w (θ w).toNNReal⟩
    let Z (w : Ω) : C := ⟨fun t => X.path 0 w - X.path t w,
      fun t => tendsto_const_nhds.sub (hX.1 w t)⟩
    let H' := fun w => ((θ w).toNNReal,H w)
    let K := fun w => kill w - ((θ w).toNNReal : Mass)
    let P := X.law x
    let Q := P.map Z
    let R := P.restrict (B ∩ {w | θ w ≠ ⊤})
    let R' := R.restrict {w | ((θ w).toNNReal : Mass) < kill w}
    R'.map (fun w => (H' w,(V w,K w))) =
      (R'.map H').prod (Q.prod (P.map kill)) := by
  let C := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
  let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
  let V (w : Ω) : C := ⟨fun t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w,
    shiftRight w (θ w).toNNReal⟩
  let Z (w : Ω) : C := ⟨fun t => X.path 0 w - X.path t w,
    fun t => tendsto_const_nhds.sub (hX.1 w t)⟩
  let H' := fun w => ((θ w).toNNReal,H w)
  let K := fun w => kill w - ((θ w).toNNReal : Mass)
  let P := X.law x
  let Q := P.map Z
  let R := P.restrict (B ∩ {w | θ w ≠ ⊤})
  let R' := R.restrict {w | ((θ w).toNNReal : Mass) < kill w}
  let E := P.map kill
  let M := (R.map H').withDensity (fun p => ENNReal.ofReal
    (Real.exp (-((T.killing : ℝ) * (p.1 : ℝ)))))
  have hτ : Measurable (fun w => (θ w).toNNReal) :=
    ENNReal.measurable_toNNReal.comp hθ.measurable'
  have hh : Measurable H' := hτ.prodMk (hH.mono hθ.measurableSpace_le le_rfl)
  have hk : Measurable K :=
    hM.sub (ENNReal.continuous_coe.measurable.comp hτ)
  have hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path X.coordinate_measurable (fun w r => hX.1 w r)
  have hv : Measurable V := Measurable.subtype_mk <| measurable_pi_lambda _ fun t =>
    (hJ.comp (hτ.prodMk measurable_id)).sub (hJ.comp ((hτ.add_const t).prodMk measurable_id))
  have hz : Measurable Z := Measurable.subtype_mk <| measurable_pi_lambda _ fun t =>
    (X.coordinate_measurable 0).sub (X.coordinate_measurable t)
  letI : IsProbabilityMeasure P := X.probability x
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hz.aemeasurable
  letI : IsProbabilityMeasure E := Measure.isProbabilityMeasure_map hM.aemeasurable
  letI : IsFiniteMeasure R := inferInstanceAs (IsFiniteMeasure (P.restrict (B ∩ {w | θ w ≠ ⊤})))
  letI : IsFiniteMeasure R' := inferInstanceAs (IsFiniteMeasure (R.restrict {w | ((θ w).toNNReal : Mass) < kill w}))
  have hQ : Q.map (Subtype.val : C → Time → ℝ) = P.map (fun w t => X.path 0 w - X.path t w) :=
    Measure.map_map measurable_subtype_coe hz
  have hLaw : R'.map (fun w => ((H' w,(V w : Time → ℝ)),K w)) =
       (M.prod (Q.map (Subtype.val : C → Time → ℝ))).prod E := by
    rw [hQ]
    exact Kyprianou.Ch10.LampertiRepair.actual_forward_residual_clock_joint_law X T kill x u F hF hX hM hI hE hK hθ B H hB hH
  letI : IsProbabilityMeasure (Q.map (Subtype.val : C → Time → ℝ)) :=
    Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  have hMass : M univ = R' univ := by
    have hu := congrArg (fun N : Measure (((Time × S) × (Time → ℝ)) × Mass) => N univ) hLaw
    have hhAll := (hh.prodMk (measurable_subtype_coe.comp hv)).prodMk hk
    calc
      M univ = (M.prod (Q.map (Subtype.val : C → Time → ℝ))).prod E univ := by
        rw [show (univ : Set (((Time × S) × (Time → ℝ)) × Mass)) = univ ×ˢ univ by simp,
          Measure.prod_prod, show (univ : Set ((Time × S) × (Time → ℝ))) = univ ×ˢ univ by simp,
          Measure.prod_prod,show (Q.map (Subtype.val : C → Time → ℝ)) univ = 1 from measure_univ,
          show E univ = 1 from measure_univ,mul_one,mul_one]
      _ = R' univ := by
        let G := fun w => ((H' w,(V w : Time → ℝ)),K w)
        have hg : Measurable G := hhAll
        have hmap : (R'.map G) univ = R' univ := (Measure.map_apply hg MeasurableSet.univ).trans (by rw [preimage_univ])
        exact hu.symm.trans hmap
  letI : IsFiniteMeasure M := ⟨hMass.symm ▸ measure_lt_top R' univ⟩
  have hLift := Kyprianou.Ch10.LampertiRepair.stopped_path_law_lifts_to_observed_subtype C R' M Q E H' V K hh hv hk hLaw
  exact Kyprianou.Ch10.LampertiRepair.stopped_triple_product_uses_actual_live_marginal R' M Q E H' V K hh hv hk hLift
