-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.volterra_equation_has_right_time_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:41:08.812419+00:00
-- url     : https://prove2.me/submissions/d940d23a-a43e-4231-99e9-404982852c95

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Time → Ω → Mass) (hY : Measurable (fun z : Time × Ω => Y z.1 z.2))
    (hRight : ∀ᵐ w ∂P, ∀ t : Time, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (H G : Mass → ℝ) (hG : Continuous G) (B : ℝ) (hBound : ∀ z, ‖G z‖ ≤ B)
    (c ψ : ℝ)
    (hVol : ∀ t : Time, (∫ w, H (Y t w) ∂P) = c + ψ *
      (∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ w, G (Y (Real.toNNReal s) w) ∂P))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun a : ℝ => ∫ w, H (Y (Real.toNNReal a) w) ∂P)
      (ψ * ∫ w, G (Y (Real.toNNReal t) w) ∂P) (Ici t) t := by
  let F (z : ℝ × Ω) := G (Y z.1.toNNReal z.2)
  let g (s : ℝ) := ∫ w, F (s,w) ∂P
  have hF : Measurable F :=
    hG.measurable.comp (hY.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hg : Measurable g := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hGb (s : ℝ) : ‖g s‖ ≤ B := by
    simpa [g] using (norm_integral_le_of_norm_le_const
      (μ := P) (f := fun w => F (s,w)) (Eventually.of_forall fun _ => hBound _))
  have hgInt : IntervalIntegrable g volume 0 t := by
    apply IntegrableOn.intervalIntegrable
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIcc 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
    exact Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hGb)
  have he : Tendsto Real.toNNReal (𝓝[Ici t] t) (𝓝[Ici t.toNNReal] t.toNNReal) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_real_toNNReal.continuousAt.continuousWithinAt,
      (show ∀ᶠ s in 𝓝[Ici t] t, s ∈ Ici t from self_mem_nhdsWithin).mono
        (fun s hs => Real.toNNReal_mono hs)⟩
  have hgR : ContinuousWithinAt g (Ici t) t := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => B)
    · exact Eventually.of_forall fun s =>
        (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun s => Eventually.of_forall fun w => hBound _
    · exact integrable_const _
    · filter_upwards [hRight] with w hw
      exact (hG.tendsto _).comp ((hw t.toNNReal).tendsto.comp he)
  have hBase := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t)
    hgInt hg.stronglyMeasurable.stronglyMeasurableAtFilter (hgR.mono Ioi_subset_Ici_self)
  have hD := (hBase.const_mul ψ).const_add c
  apply hD.congr
  · intro a ha
    have ha0 : 0 ≤ a := ht.trans ha
    have h := hVol a.toNNReal
    rwa [Real.coe_toNNReal _ ha0,← intervalIntegral.integral_of_le ha0] at h
  · have h := hVol t.toNNReal
    rwa [Real.coe_toNNReal _ ht,← intervalIntegral.integral_of_le ht] at h
