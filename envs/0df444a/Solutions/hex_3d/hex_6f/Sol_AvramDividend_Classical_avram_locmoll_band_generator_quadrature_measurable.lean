-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_generator_quadrature_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:34:13.210374+00:00
-- url     : https://prove2.me/submissions/07900e9c-978b-4586-a543-844b8a8966e7

import Mathlib
import Theorems.hex_6c.hex_b1.Thm_AvramDividend_Classical_avram_locmoll_band_generator_residual_continuous
import Theorems.hex_ff.hex_d7.Thm_AvramDividend_Classical_avram_locmoll_band_left_limit_cap
import Theorems.hex_a2.hex_76.Thm_AvramDividend_Classical_postPaymentReserve_cadlag_adapted
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Drift : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        (T/((n : ℝ)+1)) * Real.exp (-(q*(u i : ℝ))) *
          (X.generator g (Y (u i)) - q*g (Y (u i))) else 0
    ∀ n, AEStronglyMeasurable (Drift n) P := by 
  intro G Drift
  classical
  haveI : IsProbabilityMeasure P := X.isProbability
  let f : ℝ → ℝ := fun y => X.generator g y - q*g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hc : ∀ y, clip y ∈ Icc δ R := fun y =>
    ⟨le_max_left _ _,max_le (hδx.trans hxR).le (min_le_left _ _)⟩
  have hfc : ContinuousOn f (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ (hδx.trans hxR) q
  have hfclip : Continuous (f ∘ clip) :=
    hfc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  let F : ℝ≥0 → ℝ → ℝ := fun s y => Real.exp (-(q*(s : ℝ)))*f (clip y)
  have hF : Continuous (fun p : ℝ≥0 × ℝ => F p.1 p.2) := by
    exact (Real.continuous_exp.comp ((continuous_const.mul (NNReal.continuous_coe.comp continuous_fst)).neg)).mul
      (hfclip.comp continuous_snd)
  let Y : Ω → ℝ≥0 → ℝ := fun ω s => x+X.X s ω-rightLimit D s ω
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
  let Q : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n+1),
    ((T.toNNReal : ℝ)/((n : ℝ)+1))*(if u n i < θ ω then F (u n i) (Y ω (u n i)) else 0)
  have hQ (n : ℕ) (ω : Ω) : Q n ω = Drift n ω := by
    apply Finset.sum_congr rfl
    intro i hi
    change ((T.toNNReal : ℝ)/((n : ℝ)+1))*(if u n i < θ ω then F (u n i) (Y ω (u n i)) else 0) =
      (if u n i < θ ω then (T/((n : ℝ)+1))*Real.exp (-(q*(u n i : ℝ)))*(X.generator g (Y ω (u n i))-q*g (Y ω (u n i))) else 0)
    by_cases hm : u n i < θ ω
    · simp only [if_pos hm,Real.coe_toNNReal _ hT,F,clip,min_eq_right (hprefix ω _ hm).2,max_eq_right (hprefix ω _ hm).1,Y,f]
      ring
    · simp only [if_neg hm,mul_zero]
  have hθm : Measurable (fun ω => (θ ω : WithTop ℝ≥0)) := hstop.measurable'
  have hYm (s : ℝ≥0) : Measurable (fun ω => Y ω s) :=
    ((postPaymentReserve_cadlag_adapted X x D hD.1.1).2.2 s).mono (𝓕.rightCont.le s) le_rfl
  have hm : ∀ n, AEStronglyMeasurable (Q n) P := by
    intro n
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro i hi
    apply measurable_const.mul
    apply Measurable.ite
    · simpa only [WithTop.coe_lt_coe] using
        (measurableSet_lt measurable_const hθm : MeasurableSet {ω | ((u n i : ℝ≥0) : WithTop ℝ≥0) < θ ω})
    · exact hF.measurable.comp (measurable_const.prodMk (hYm _))
    · exact measurable_const
  intro n
  apply (hm n).congr
  exact Filter.Eventually.of_forall (hQ n)
