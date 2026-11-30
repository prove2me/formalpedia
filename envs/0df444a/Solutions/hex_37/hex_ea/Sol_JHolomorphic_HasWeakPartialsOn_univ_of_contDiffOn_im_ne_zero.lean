-- Prove2me | solution 1 for JHolomorphic.HasWeakPartialsOn.univ_of_contDiffOn_im_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T16:13:15.213607+00:00
-- url     : https://prove2.me/submissions/6ed1a536-56e1-48e7-8bae-474c09e169a2

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_e0.hex_96.Thm_JHolomorphic_integral_eq_zero_of_hasDerivAt_off
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact



namespace JHolomorphic

open MeasureTheory Set Filter Topology
open scoped ContDiff

theorem HasWeakPartialsOn.univ_of_contDiffOn_im_ne_zero_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u : ℂ → E} (hc : Continuous u)
    (hcs : HasCompactSupport u) (hu : ContDiffOn ℝ 1 u {z : ℂ | z.im ≠ 0})
    (hs : Integrable (fun z => fderiv ℝ u z 1)) (ht : Integrable (fun z => fderiv ℝ u z Complex.I)) :
    HasWeakPartialsOn Set.univ u (fun z => fderiv ℝ u z 1) (fun z => fderiv ℝ u z Complex.I) := by
  intro φ hφ hφc _
  have hUo : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  have hud : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℝ u z := fun z hz =>
    (hu.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by norm_num)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφfc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  -- the general identity in a direction `v`
  have hint : ∀ v : ℂ, Integrable (fun z => fderiv ℝ u z v) →
      Integrable (fun z => fderiv ℝ φ z v • u z + φ z • fderiv ℝ u z v) := by
    intro v hv
    refine Integrable.add ?_ ?_
    · refine Continuous.integrable_of_hasCompactSupport
        ((hφfc.clm_apply continuous_const).smul hc) ?_
      exact hcs.smul_left
    · exact hv.smul_of_top_right (hφ.continuous.memLp_top_of_hasCompactSupport hφc _)
  -- the parametrisation `(s, t) ↦ s + t i`
  set cp : ℝ → ℝ → ℂ := fun s t => (s : ℂ) + (t : ℂ) * Complex.I with hcp
  have hcp_im : ∀ s t, (cp s t).im = t := fun s t => by simp [hcp]
  have hcp_eq : ∀ x : ℝ × ℝ, Complex.measurableEquivRealProd.symm x = cp x.1 x.2 := fun x => by
    apply Complex.ext <;> simp [hcp, Complex.measurableEquivRealProd, Complex.equivRealProd]
  have hfub : ∀ F : ℂ → E, Integrable F →
      ∫ z, F z = ∫ x : ℝ × ℝ, F (cp x.1 x.2) ∂(volume.prod volume) := by
    intro F _
    have h := Complex.volume_preserving_equiv_real_prod.integral_comp'
      (fun x => F (Complex.measurableEquivRealProd.symm x))
    simp only [MeasurableEquiv.symm_apply_apply] at h
    rw [h, ← Measure.volume_eq_prod]
    simp only [hcp_eq]
  have hfubI : ∀ F : ℂ → E, Integrable F →
      Integrable (fun x : ℝ × ℝ => F (cp x.1 x.2)) (volume.prod volume) := by
    intro F hF
    rw [← Measure.volume_eq_prod]
    have h := (Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _) (g := F)
    have h2 := h.2 hF
    refine h2.congr (Eventually.of_forall fun x => ?_)
    simp [hcp_eq]
  -- derivative along lines
  have hline : ∀ (c : ℝ → ℂ) (v : ℂ) (r : ℝ), HasDerivAt c v r → (c r).im ≠ 0 →
      HasDerivAt (fun r : ℝ => φ (c r) • u (c r))
        (fderiv ℝ φ (c r) v • u (c r) + φ (c r) • fderiv ℝ u (c r) v) r := by
    intro c v r hcv hr
    have h1 := (hφd _).hasFDerivAt.comp_hasDerivAt r hcv
    have h2 := (hud _ hr).hasFDerivAt.comp_hasDerivAt r hcv
    exact (h1.smul h2).congr_deriv (add_comm _ _)
  have hcs_line : ∀ c : ℝ → ℂ, Continuous c → (∀ r, |r| ≤ ‖c r‖) →
      HasCompactSupport (fun r : ℝ => φ (c r) • u (c r)) := by
    intro c hc' hbd
    obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.exists_norm_le
    have hK : IsCompact (c ⁻¹' tsupport u) := by
      refine Metric.isCompact_of_isClosed_isBounded ((isClosed_tsupport u).preimage hc') ?_
      rw [isBounded_iff_forall_norm_le]
      exact ⟨R, fun r hr => (Real.norm_eq_abs r ▸ hbd r).trans (hR _ hr)⟩
    refine HasCompactSupport.intro hK fun r hr => ?_
    simp [image_eq_zero_of_notMem_tsupport hr]
  have hcpc : ∀ t : ℝ, Continuous fun s : ℝ => cp s t := fun t => by fun_prop
  have hcpc' : ∀ s : ℝ, Continuous fun t : ℝ => cp s t := fun s => by fun_prop
  have hgc : ∀ c : ℝ → ℂ, Continuous c → Continuous (fun r : ℝ => φ (c r) • u (c r)) :=
    fun c hc' => (hφ.continuous.comp hc').smul (hc.comp hc')
  have hdS : ∀ s t : ℝ, HasDerivAt (fun s : ℝ => cp s t) 1 s := fun s t => by
    simpa [hcp] using ((hasDerivAt_id s).ofReal_comp).add_const ((t : ℂ) * Complex.I)
  have hdT : ∀ s t : ℝ, HasDerivAt (fun t : ℝ => cp s t) Complex.I t := fun s t => by
    simpa [hcp] using (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add (s : ℂ)
  have hreS : ∀ s t : ℝ, |s| ≤ ‖cp s t‖ := fun s t => by
    simpa [hcp] using Complex.abs_re_le_norm (cp s t)
  have hreT : ∀ s t : ℝ, |t| ≤ ‖cp s t‖ := fun s t => by
    simpa [hcp] using Complex.abs_im_le_norm (cp s t)
  have hae0 : ∀ᵐ t : ℝ, t ≠ 0 := by
    have := measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := (0 : ℝ)))
    filter_upwards [this] with t ht using ht
  have hsum : ∀ v : ℂ, Integrable (fun z => fderiv ℝ u z v) →
      ∫ z, (fderiv ℝ φ z v • u z + φ z • fderiv ℝ u z v) = 0 →
      ∫ z, fderiv ℝ φ z v • u z = -∫ z, φ z • fderiv ℝ u z v := by
    intro v hv h0
    have hI := hint v hv
    have i1 : Integrable fun z => fderiv ℝ φ z v • u z :=
      Continuous.integrable_of_hasCompactSupport ((hφfc.clm_apply continuous_const).smul hc)
        hcs.smul_left
    have i2 : Integrable fun z => φ z • fderiv ℝ u z v :=
      hv.smul_of_top_right (hφ.continuous.memLp_top_of_hasCompactSupport hφc _)
    rw [integral_add i1 i2] at h0
    exact eq_neg_of_add_eq_zero_left h0
  refine ⟨hsum 1 hs ?_, hsum Complex.I ht ?_⟩
  · rw [hfub _ (hint 1 hs), integral_prod_symm _ (hfubI _ (hint 1 hs))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae0, (hfubI _ (hint 1 hs)).prod_left_ae] with t ht hit
    exact integral_eq_zero_of_hasDerivAt_off 0 (hgc _ (hcpc t))
      (hcs_line _ (hcpc t) fun s => hreS s t)
      (fun s _ => hline _ 1 s (hdS s t) (by rw [hcp_im]; exact ht)) hit
  · rw [hfub _ (hint _ ht), integral_prod _ (hfubI _ (hint _ ht))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(hfubI _ (hint _ ht)).prod_right_ae] with s his
    exact integral_eq_zero_of_hasDerivAt_off 0 (hgc _ (hcpc' s))
      (hcs_line _ (hcpc' s) fun t => hreT s t)
      (fun t htt => hline _ Complex.I t (hdT s t) (by rw [hcp_im]; exact htt)) his

end JHolomorphic

open JHolomorphic JHolomorphic.HasWeakPartialsOn

open MeasureTheory
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u : ℂ → E} (hc : Continuous u)
    (hcs : HasCompactSupport u) (hu : ContDiffOn ℝ 1 u {z : ℂ | z.im ≠ 0})
    (hs : Integrable (fun z => fderiv ℝ u z 1)) (ht : Integrable (fun z => fderiv ℝ u z Complex.I)) :
    HasWeakPartialsOn Set.univ u (fun z => fderiv ℝ u z 1) (fun z => fderiv ℝ u z Complex.I) :=
  HasWeakPartialsOn.univ_of_contDiffOn_im_ne_zero_aux hc hcs hu hs ht
