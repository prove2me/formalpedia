-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_first_primitive_residual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:47:57.938502+00:00
-- url     : https://prove2.me/submissions/83377416-b2db-4f6d-b34c-a0962f868040

import Theorems.hex_1a.hex_7c.Thm_LoeffenRenaud2010_Bridges_right_continuous_laplace_one
import Theorems.hex_fc.hex_31.Thm_LoeffenRenaud2010_Bridges_actual_primitive_residual_laplace
import Theorems.hex_3a.hex_7e.Thm_LoeffenRenaud2010_Bridges_actual_primitive_jump_integral_right_derivative
import Theorems.hex_01.hex_2b.Thm_LoeffenRenaud2010_Bridges_scale_primitive_continuous_derivative
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hC : ContDiffOn ℝ 1 W (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative W)
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (hi : ∀ t > 0, X.GeneratorIntegrable (LoeffenRenaud2010.integratedScale W) t) :
    ∀ x > 0, X.generator (LoeffenRenaud2010.integratedScale W) x-
      q*LoeffenRenaud2010.integratedScale W x=1 := by
  let I := LoeffenRenaud2010.integratedScale W
  let R := fun t => X.generator I t-q*I t
  let K := fun t => ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand I t y ∂X.ν
  have hσ0 : X.σ^2*W 0=0 := by
    rcases X.σ_nonneg.eq_or_lt with h|h
    · simp [← h]
    · rw [AvramDividend.Classical.scaleFunction_zero_origin_gaussian_without_standing X q hq W hW h,mul_zero]
  have hI := (LoeffenRenaud2010.Bridges.scale_primitive_continuous_derivative W hW.2.2.1).2
  have hID (t : ℝ) (ht : 0 < t) : iteratedDeriv 2 I t = deriv W t := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with z hz
    exact (hI z hz).deriv
  have hRc (x : ℝ) (hx : 0 < x) : ContinuousWithinAt R (Ici x) x := by
    have hcW := (hC.continuousOn x hx).continuousAt (Ioi_mem_nhds hx)
    have hcD := ((hC.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)) x hx).continuousAt
      (Ioi_mem_nhds hx)
    have hcJ := (LoeffenRenaud2010.Bridges.actual_primitive_jump_integral_right_derivative
      X q W hW hm hC hLip hi x hx).continuousWithinAt
    have H : ContinuousWithinAt (fun t => X.σ^2/2*deriv W t+X.c*W t+K t-q*I t) (Ici x) x :=
      (((hcD.continuousWithinAt.const_mul _).add (hcW.continuousWithinAt.const_mul _)).add hcJ).sub
        ((hI x hx).continuousAt.continuousWithinAt.const_mul _)
    apply H.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin (s := Ici x) (a := x)] with t ht
      have ht0 : 0 < t := hx.trans_le ht
      simp only [R,SpectrallyNegativeLevy.generator,hID t ht0,show deriv I t=W t from (hI t ht0).deriv,K]
    · simp only [R,SpectrallyNegativeLevy.generator,hID x hx,show deriv I x=W x from (hI x hx).deriv,K]
  obtain ⟨b,hb,hbψ⟩ : ∃ t : ℝ, 0 ≤ t ∧ ∀ θ : ℝ, t ≤ θ → q < X.ψ θ := by
    by_cases h : X.BoundedVariation
    · have hd : 0 < X.drift := lt_of_not_ge (fun hl => hX ⟨h,Or.inl hl⟩)
      exact AvramDividend.Classical.p2m81_bv_driftpos_eventual_psi_above_no_standing_public X q hq hd h
    · exact AvramDividend.Classical.chat04_psi_eventually_gt_of_unbounded_variation X q hq h
  exact LoeffenRenaud2010.Bridges.right_continuous_laplace_one R b hb hRc (fun θ hθ =>
    LoeffenRenaud2010.Bridges.actual_primitive_residual_laplace X q W hW hC hσ0 θ (hb.trans_lt hθ) (hbψ θ hθ.le))
