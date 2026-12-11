-- Prove2me | solution 1 for Loeffen2008.Bridges.scaleHarmonicResidualBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:42:28.539078+00:00
-- url     : https://prove2.me/submissions/deec5f4c-5103-4578-97bf-b58090bf13e1

import Theorems.hex_89.hex_d0.Thm_Loeffen2008_Bridges_bvOriginFromSlopeNoStanding
import Theorems.hex_ba.hex_9f.Thm_Loeffen2008_Bridges_bvWeightedResidualNoStanding
import Theorems.hex_86.hex_89.Thm_Loeffen2008_Bridges_laplaceAEUniqueNonnegative
import Theorems.hex_47.hex_a2.Thm_Loeffen2008_Bridges_bvResidualRightContinuous
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hBV : X.BoundedVariation)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ x : ℝ, 0 < x → X.generator W x - q*W x = 0 := by
  have rightContinuousZeroOfAE : ∀ (f : ℝ → ℝ)
    (hc : ∀ x > 0, ContinuousWithinAt f (Ici x) x)
    (hAE : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), f x = 0),
  ∀ x > 0, f x = 0 := by
    intro f hc hAE
    intro x hx
    let Z : Set ℝ := {y | x < y ∧ f y = 0}
    have hCl : x ∈ closure Z := by
      refine Metric.mem_closure_iff.mpr ?_
      intro ε hε
      let B : Set ℝ := Ioo x (x+ε/2)
      have hB : volume B ≠ 0 := by
        exact (by
          dsimp [B]
          rw [Real.volume_Ioo]
          exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < (x+ε/2)-x)).ne')
      haveI : NeBot (ae (volume.restrict B)) := ae_neBot.mpr (fun hm =>
        hB (by simpa using
          congrArg (fun m : Measure ℝ => m univ) hm))
      have hsub : B ⊆ Ioi (0:ℝ) := fun y hy => hx.trans hy.1
      have hz : ∀ᵐ y ∂volume.restrict B, f y = 0 :=
        ae_mono (Measure.restrict_mono hsub le_rfl) hAE
      obtain ⟨y,hy,hy0⟩ := ((ae_restrict_mem (μ := volume) (show MeasurableSet B from measurableSet_Ioo)).and hz).exists
      refine ⟨y,⟨hy.1,hy0⟩,?_⟩
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy.1.le)]
      linarith [hy.2]
    letI : NeBot (𝓝[Z] x) := mem_closure_iff_nhdsWithin_neBot.mp hCl
    have ht := (hc x hx).tendsto.mono_left
      (nhdsWithin_mono x (show Z ⊆ Ici x from fun y hy => hy.1.le))
    have hZev : ∀ᶠ y in 𝓝[Z] x, y ∈ Z := self_mem_nhdsWithin
    have hz : f =ᶠ[𝓝[Z] x] fun _ => 0 := hZev.mono (fun y hy => hy.2)
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hz.symm)
  let R : ℝ → ℝ := fun x => X.generator W x-q*W x
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hOrigin := Loeffen2008.Bridges.bvOriginFromSlopeNoStanding X hX hBV q W hW
  have hw := Loeffen2008.Bridges.bvWeightedResidualNoStanding X hBV q hq W hW hreg hOrigin
  have risk : Noba2018.Periodic.RiskModel X := ⟨hX,inferInstance,hcomplete⟩
  obtain ⟨hφ,_,hdom⟩ :=
    Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain X risk q hq
  let b := Noba2018.Periodic.phi X q
  have hLap (θ : ℝ) (hθ : b < θ) :
      Integrable (fun x => Real.exp (-θ*x)*R x) μ ∧
        (∫ x, Real.exp (-θ*x)*R x ∂μ) = 0 := by
    have H := hw θ (hφ.trans hθ).le ((hdom θ (hφ.trans hθ).le).1 hθ)
    simpa [R,μ,IntegrableOn,neg_mul] using H
  have hMeas : AEMeasurable R μ := by
    have hm := (hLap (b+1) (by linarith)).1.aemeasurable
    have he : AEMeasurable (fun x : ℝ => Real.exp ((b+1)*x)) μ := by fun_prop
    apply (he.mul hm).congr
    exact Eventually.of_forall (fun x => by
      change Real.exp ((b+1)*x) * (Real.exp (-(b+1)*x) * R x) = R x
      rw [← mul_assoc, ← Real.exp_add, show (b+1)*x + (-(b+1))*x = 0 by ring,
        Real.exp_zero,one_mul])
  let p : ℝ → ℝ := fun x => max (R x) 0
  let m : ℝ → ℝ := fun x => max (-(R x)) 0
  have hp : AEMeasurable p μ := hMeas.sup aemeasurable_const
  have hm : AEMeasurable m μ := hMeas.neg.sup aemeasurable_const
  have hPQ (θ : ℝ) (hθ : b<θ) :
      IntegrableOn (fun x => Real.exp (-θ*x)*p x) (Ioi 0) ∧
      IntegrableOn (fun x => Real.exp (-θ*x)*m x) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), Real.exp (-θ*x)*p x) =
        ∫ x in Ioi (0:ℝ), Real.exp (-θ*x)*m x := by
    obtain ⟨hI,hZ⟩ := hLap θ hθ
    have he : AEMeasurable (fun x : ℝ => Real.exp (-θ*x)) μ := by fun_prop
    have Dom (F : ℝ → ℝ) (hF : AEMeasurable F μ) (hn : ∀ x, 0 ≤ F x)
        (hd : ∀ x, F x ≤ |R x|) :
        Integrable (fun x => Real.exp (-θ*x)*F x) μ := by
      apply hI.abs.mono' (he.mul hF).aestronglyMeasurable
      exact Eventually.of_forall (fun x => by
        change ‖Real.exp (-θ*x)*F x‖ ≤ |Real.exp (-θ*x)*R x|
        simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _),abs_of_nonneg (hn x)]
        exact mul_le_mul_of_nonneg_left (hd x) (Real.exp_nonneg _))
    have ip := Dom p hp (fun x => le_max_right _ _) (fun x => max_le (le_abs_self _) (abs_nonneg _))
    have im := Dom m hm (fun x => le_max_right _ _) (fun x => max_le (neg_le_abs _) (abs_nonneg _))
    have hpEq : (fun x => Real.exp (-θ*x)*p x) =
          (fun x => Real.exp (-θ*x)*R x) + (fun x => Real.exp (-θ*x)*m x) := by
      funext x
      by_cases h : 0 ≤ R x
      · simp [p,m,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      · have hh := le_of_not_ge h
        simp [p,m,max_eq_right hh,max_eq_left (neg_nonneg.mpr hh),Pi.add_apply]
    refine ⟨ip,im,?_⟩
    change (∫ x, Real.exp (-θ*x)*p x ∂μ) = ∫ x, Real.exp (-θ*x)*m x ∂μ
    rw [hpEq]
    change (∫ x, Real.exp (-θ*x)*R x + Real.exp (-θ*x)*m x ∂μ) = _
    rw [integral_add hI im,hZ,zero_add]
  have hEq := Loeffen2008.Bridges.laplaceAEUniqueNonnegative p m b hp hm
    (fun x _ => le_max_right _ _) (fun x _ => le_max_right _ _) hPQ
  have hZero : ∀ᵐ x ∂μ, R x = 0 := by
    filter_upwards [hEq] with x hx
    by_cases h : 0 ≤ R x
    · simpa [p,m,max_eq_left h,max_eq_right (neg_nonpos.mpr h)] using hx
    · have hh := le_of_not_ge h
      simpa [p,m,max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)] using hx
  exact rightContinuousZeroOfAE R
    (Loeffen2008.Bridges.bvResidualRightContinuous X hBV q W hW hreg) hZero
