-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.sourceActualSignedRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:55:32.27142+00:00
-- url     : https://prove2.me/submissions/b7c161a7-fb31-4aad-970c-f90d48b8ec45

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
import Theorems.hex_aa.hex_96.Thm_Kyprianou_Ch09_McKean_sourceActualRestart
import Theorems.hex_0e.hex_94.Thm_Kyprianou_Ch09_McKean_gatedProductRemoveRestrict
import Theorems.hex_fb.hex_35.Thm_Kyprianou_Ch09_AppellLane_signedRestartOfKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The actual exponential-horizon restart is valid for bounded signed
payoffs of the stopped position, fresh path and residual horizon. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : SourceModel P X F)
    (e : E → WithTop ℝ≥0) (q : ℝ) (he : AEMeasurable e ν)
    (hE : ExponentialHorizon ν q e)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ)
    (H : ((ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) × WithTop ℝ≥0 → ℝ)
    (hH : Measurable H) (B : ℝ) (hB : ∀ p, ‖H p‖ ≤ B) :
    let T := fun ω => (τ ω).untopD (0 : ℝ≥0)
    let U := fun ω => (T ω, X (T ω) ω)
    let Z := fun ω u => X (T ω+u) ω - X (T ω) ω
    let P' := P.restrict {ω | τ ω ≠ ⊤}
    let M := ν.map e
    let C := {p : Ω × WithTop ℝ≥0 | τ p.1 < p.2}
    (∫ p, C.indicator (fun r => H ((U r.1,Z r.1),
        r.2-(T r.1 : WithTop ℝ≥0))) p ∂(P.prod M)) =
    ∫ ω, Real.exp (-q*(T ω : ℝ)) *
      (∫ r : Ω × WithTop ℝ≥0, H ((U ω,fun s => X s r.1),r.2) ∂(P.prod M)) ∂P' := by
  intro T U Z P' M C
  obtain ⟨hτm,hU,hZ,_⟩ := Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw P F X hX τ hτ
  obtain ⟨hMprob,_⟩ := Kyprianou.Ch09.McKean.actualHorizonPushforward ν q e he hE
  haveI : IsProbabilityMeasure M := hMprob
  have hC : MeasurableSet C := measurableSet_lt (hτm.comp measurable_fst) measurable_snd
  let Y := fun w t => X t w
  have hY : Measurable Y := by
    apply measurable_pi_lambda
    intro t
    have hXf : Measurable[F t] (X t) := by
      apply Measurable.of_comap_le
      rw [hX.2.1 t]
      apply le_sup_of_le_left
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    exact hXf.mono (F.le t) le_rfl
  let a := fun r : Ω × WithTop ℝ≥0 => H ((U r.1,Z r.1),r.2-(T r.1 : WithTop ℝ≥0))
  let G := fun p : Ω × (Ω × WithTop ℝ≥0) => H ((U p.1,Y p.2.1),p.2.2)
  let d := fun w => ENNReal.ofReal (Real.exp (-q*(T w : ℝ)))
  have hTm : Measurable T := measurable_fst.comp hU
  let R := fun p : Ω × WithTop ℝ≥0 => p.2 - (T p.1 : WithTop ℝ≥0)
  have hR : Measurable R := by
    have e : R = fun p => if p.2 = ⊤ then ⊤ else
        ((p.2.untopD 0 - T p.1 : ℝ≥0) : WithTop ℝ≥0) := by
      funext p
      rcases p with ⟨w,r⟩
      induction r using WithTop.recTopCoe with
      | top =>
        change (⊤ : WithTop ℝ≥0) - (T w : WithTop ℝ≥0) =
          if (⊤ : WithTop ℝ≥0) = ⊤ then ⊤ else _
        rw [if_pos rfl, WithTop.top_sub_coe]
      | coe r => simp only [R, WithTop.coe_ne_top, if_false, WithTop.untopD_coe, WithTop.coe_sub]
    rw [e]
    exact measurable_const.ite ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage
      measurable_snd) (((measurable_snd.untopD 0).sub (hTm.comp measurable_fst)).withTop_coe)
  have hDm : Measurable d := (Real.measurable_exp.comp
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp hTm))).ennreal_ofReal
  have hAm : Measurable a := hH.comp (((hU.prodMk hZ).comp measurable_fst).prodMk hR)
  have hGm : Measurable G := hH.comp (((hU.comp measurable_fst).prodMk
    (hY.comp (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  have hAi : Integrable a ((P.prod M).restrict C) :=
    (integrable_const B).mono' hAm.aestronglyMeasurable (Filter.Eventually.of_forall fun _ => hB _)
  have hKernel (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
      (∫⁻ r, φ (a r) ∂((P.prod M).restrict C)) =
        ∫⁻ w, d w * (∫⁻ r, φ (G (w,r)) ∂(P.prod M)) ∂P' := by
    rw [← lintegral_indicator hC,
      ← Kyprianou.Ch09.McKean.gatedProductRemoveRestrict P M τ hτm (fun r => φ (a r))]
    exact Kyprianou.Ch09.McKean.sourceActualRestart P ν F X hX e q he hE τ hτ
      (φ ∘ H) (hφ.comp hH)
  rw [integral_indicator hC]
  have hEqual := Kyprianou.Ch09.AppellLane.signedRestartOfKernel
    ((P.prod M).restrict C) P' (P.prod M) d hDm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) a hAi G hGm hKernel
  simpa only [d,G,Y,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hEqual
