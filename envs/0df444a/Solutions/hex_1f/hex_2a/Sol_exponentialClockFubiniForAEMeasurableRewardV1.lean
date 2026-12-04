-- Prove2me | solution 1 for exponentialClockFubiniForAEMeasurableRewardV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:04:07.331051+00:00
-- url     : https://prove2.me/submissions/4aff4e92-db48-4fee-9e5f-5e9165dae5bf

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Q : Measure (Omega × NNReal)) (q : ℝ) (hq : 0 < q)
    (hFub : ∀ K : Omega × NNReal → ENNReal, Measurable K →
      (∫⁻ z, K z ∂Q) = ENNReal.ofReal q *
        (∫⁻ w : Omega, ∫⁻ t : ℝ in Ioi 0,
          ENNReal.ofReal (Real.exp (-q*t)) * K (w,t.toNNReal) ∂volume ∂P))
    (f : Omega × NNReal → ENNReal) (hf : AEMeasurable f Q) :
    (∫⁻ z, f z ∂Q) = ENNReal.ofReal q *
      (∫⁻ w : Omega, ∫⁻ t : ℝ in Ioi 0,
        ENNReal.ofReal (Real.exp (-q*t)) * f (w,t.toNNReal) ∂volume ∂P) ∧
    ∃ g : Omega × NNReal → ENNReal, Measurable g ∧
      ∀ᵐ w ∂P, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 0)),
        f (w,t.toNNReal) = g (w,t.toNNReal) := by
  classical
  obtain ⟨g,hgm,hfg⟩ := hf
  let V := (volume : Measure ℝ).restrict (Ioi 0)
  let d (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  have hd : Measurable d := by dsimp only [d]; fun_prop
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
  let K : Omega × NNReal → ENNReal := N.indicator (fun _ => 1)
  have hKm : Measurable K := measurable_const.indicator hNm
  let W (w : Omega) (t : ℝ) := d t * K (w,t.toNNReal)
  have hW : Measurable (Function.uncurry W) := by
    change Measurable (fun z : Omega × ℝ => d z.2 * K (z.1,z.2.toNNReal))
    exact (hd.comp measurable_snd).mul (hKm.comp
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
  have hWsection (w : Omega) : Measurable (W w) :=
    hW.comp (measurable_const.prodMk measurable_id)
  have hz := hFub K hKm
  change (∫⁻ z, K z ∂Q) = ENNReal.ofReal q * (∫⁻ w, ∫⁻ t, W w t ∂V ∂P) at hz
  have hNK : (∫⁻ z, K z ∂Q) = 0 :=
    (lintegral_indicator_one (μ := Q) hNm).trans hN0
  rw [hNK] at hz
  have hOuter : (∫⁻ w, ∫⁻ t, W w t ∂V ∂P) = 0 := by
    rcases mul_eq_zero.mp hz.symm with h | h
    · exact ((ne_of_gt (ENNReal.ofReal_pos.mpr hq)) h).elim
    · exact h
  have hInner : ∀ᵐ w ∂P, (∫⁻ t, W w t ∂V) = 0 :=
    (lintegral_eq_zero_iff' hW.lintegral_prod_right.aemeasurable).mp hOuter
  have hAE : ∀ᵐ w ∂P, ∀ᵐ t ∂V, f (w,t.toNNReal) = g (w,t.toNNReal) := by
    filter_upwards [hInner] with w hw
    have hZ := (lintegral_eq_zero_iff' (hWsection w).aemeasurable).mp hw
    filter_upwards [hZ] with t ht
    by_contra! hfne
    have hM : (w,t.toNNReal) ∈ N := hN hfne
    have hpos : 0 < d t := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    change d t * K (w,t.toNNReal) = 0 at ht
    rw [show K (w,t.toNNReal) = 1 from indicator_of_mem hM _,mul_one] at ht
    exact (ne_of_gt hpos) ht
  refine ⟨?_,g,hgm,hAE⟩
  rw [lintegral_congr_ae hfg,hFub g hgm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hAE] with w hw
  apply lintegral_congr_ae
  filter_upwards [hw] with t ht
  rw [ht]
