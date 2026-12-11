-- Prove2me | solution 1 for Loeffen2008.Bridges.generatorBoundOfMonotoneScaleDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:28:24.454844+00:00
-- url     : https://prove2.me/submissions/e1717fa9-ed69-4b4a-b3b2-22fcff32ed4e

import Mathlib
import Theorems.hex_97.hex_b7.Thm_Loeffen2008_Bridges_scaleDerivativePositiveAndDivergent
import Theorems.hex_24.hex_47.Thm_Loeffen2008_Bridges_barrierVsNormalizedScale
import Theorems.hex_05.hex_8d.Thm_Loeffen2008_Bridges_scaleHarmonicOnPositive
import Theorems.hex_64.hex_69.Thm_AvramDividend_Classical_barrierValue_generatorIntegrable_above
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
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0))))
    : let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
      let a := sSup S
      IsGreatest S a → MonotoneOn (scaleDeriv W) (Ici a) →
      ∀ x : ℝ, a < x → X.GeneratorIntegrable (barrierValue W a) x ∧
        X.generator (barrierValue W a) x - q * barrierValue W a x ≤ 0 := by
  have generatorResidualComparison : ∀ (q x : ℝ) (hq : 0 ≤ q)
    (f g : ℝ → ℝ) (hf : X.GeneratorIntegrable f x)
    (hg : X.GeneratorIntegrable g x)
    (hval : g x ≤ f x) (hD : deriv f x = deriv g x)
    (hσ : X.σ ^ 2 / 2 * iteratedDeriv 2 f x ≤ X.σ ^ 2 / 2 * iteratedDeriv 2 g x)
    (hdown : ∀ z : ℝ, z < 0 → f (x+z) - g (x+z) ≤ f x - g x),
  X.generator f x - q*f x ≤ X.generator g x - q*g x := by
    intro q x hq f g hf hg hval hD hσ hdown
    have hI :
        (∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand f x z ∂X.ν) ≤
        ∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand g x z ∂X.ν := by
      apply integral_mono_ae hf hg
      filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with z hz
      unfold SpectrallyNegativeLevy.generatorIntegrand
      rw [hD]
      linarith [hdown z hz]
    have hqv := mul_le_mul_of_nonneg_left hval hq
    unfold SpectrallyNegativeLevy.generator
    rw [hD]
    linarith
  dsimp only
  intro ha hmono x hx
  let S : Set ℝ := {a | 0 ≤ a ∧ ∀ z : ℝ, 0 ≤ z → scaleDeriv W a ≤ scaleDeriv W z}
  let a := sSup S
  let d := deriv W x
  let f := barrierValue W a
  let g : ℝ → ℝ := fun z => W z / d
  change IsGreatest S a at ha
  change MonotoneOn (scaleDeriv W) (Ici a) at hmono
  change a < x at hx
  have ha0 : 0 ≤ a := ha.1.1
  have hx0 : 0 < x := ha0.trans_lt hx
  have hdiff := hreg.1.differentiableOn (by norm_num)
  obtain ⟨hpos, _, φ,hφ,hGrad⟩ :=
    Loeffen2008.Bridges.scaleDerivativePositiveAndDivergent X hX hcomplete q hq W hW hreg.1
  have hd : 0 < d := hpos x hx0
  have hdne : d ≠ 0 := hd.ne'
  have hda (ha' : 0 < a) : 0 < deriv W a ∧ deriv W a ≤ d := by
    refine ⟨hpos a ha',?_⟩
    have H := ha.1.2 x hx0.le
    simpa [scaleDeriv,ha'.ne',hx0.ne',d] using H
  have hDle (z : ℝ) (hz : z ∈ Ioo a x) : deriv W z ≤ d := by
    have hz0 : 0 < z := ha0.trans_lt hz.1
    have H := hmono hz.1.le hx.le hz.2.le
    simpa [scaleDeriv,hz0.ne',hx0.ne',d] using H
  have hWa : 0 ≤ W 0 := hW.2.1 0 le_rfl
  have hzero : W 0 / d ≤ divE (W 0) (scaleDeriv W a) := by
    by_cases h0 : W 0 = 0
    · simp [h0,divE]
    rcases eq_or_lt_of_le ha0 with hZ | hP
    · have hlower : ((φ * W 0 : ℝ) : EReal) ≤ derivZeroPlus W := by
        unfold derivZeroPlus
        apply le_liminf_of_le (by isBoundedDefault)
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact EReal.coe_le_coe_iff.mpr ((mul_le_mul_of_nonneg_left
          (hW.2.2.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (mem_Ioi.mp hz).le)
            (mem_Ioi.mp hz).le) hφ.le).trans
          (hGrad z (mem_Ioi.mp hz)))
      have hp : (0:EReal) < derivZeroPlus W :=
        (EReal.coe_pos.mpr (mul_pos hφ (lt_of_le_of_ne hWa (Ne.symm h0)))).trans_le hlower
      have hh := ha.1.2 x hx0.le
      have hu : derivZeroPlus W ≤ (d : EReal) := by
        simpa [scaleDeriv,←hZ,hx0.ne',d] using hh
      have hnt : derivZeroPlus W ≠ ⊤ := ne_of_lt (hu.trans_lt (EReal.coe_lt_top d))
      have hnb : derivZeroPlus W ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe (0:ℝ)).trans hp)
      have hreal := EReal.coe_toReal hnt hnb
      have hpos' : 0 < (derivZeroPlus W).toReal := by
        apply EReal.coe_pos.mp
        rwa [hreal]
      have hle' : (derivZeroPlus W).toReal ≤ d := by
        apply EReal.coe_le_coe_iff.mp
        rwa [hreal]
      simpa [scaleDeriv,←hZ,divE,hnt] using div_le_div_of_nonneg_left hWa hpos' hle'
    · obtain ⟨hp,hle⟩ := hda hP
      simpa [scaleDeriv,hP.ne',divE] using div_le_div_of_nonneg_left hWa hp hle
  have hCmp := Loeffen2008.Bridges.barrierVsNormalizedScale W a x ha0 hx hW.1
    hW.2.2.1 hW.2.2.2.1 hdiff hd hda hDle hzero
  have hfI : X.GeneratorIntegrable f x :=
    barrierValue_generatorIntegrable_above X q W hW a x ha0 hx
  let k := d⁻¹
  have hgForm : g = fun u => k * W u := by ext u; simp [g,k,div_eq_mul_inv,mul_comm]
  have hg1 : deriv g x = 1 := by
    rw [hgForm,deriv_const_mul_field]
    exact inv_mul_cancel₀ hdne
  have hg2 : iteratedDeriv 2 g x = k*iteratedDeriv 2 W x := by
    rw [hgForm,iteratedDeriv_const_mul_field]
  obtain ⟨hWI,hWH⟩ := Loeffen2008.Bridges.scaleHarmonicOnPositive
    X hX hcomplete q hq W hW hreg x hx0
  have hGI : ∀ z, SpectrallyNegativeLevy.generatorIntegrand g x z =
      k * SpectrallyNegativeLevy.generatorIntegrand W x z := by
    intro z
    unfold SpectrallyNegativeLevy.generatorIntegrand
    have hgD : deriv g x = k*deriv W x := by rw [hgForm, deriv_const_mul_field]
    rw [hgD,hgForm]
    ring
  have hgI : X.GeneratorIntegrable g x :=
    (hWI.const_mul k).congr (Eventually.of_forall (fun z => (hGI z).symm))
  have hgH : X.generator g x - q*g x = 0 := by
    have hgD : deriv g x = k*deriv W x := by rw [hgForm, deriv_const_mul_field]
    unfold SpectrallyNegativeLevy.generator
    rw [hgD,hg2]
    simp_rw [hGI]
    rw [integral_const_mul, hgForm]
    change X.σ ^ 2 / 2 * (k * iteratedDeriv 2 W x) + X.c * (k*deriv W x) +
      k * (∫ y in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand W x y ∂X.ν) -
        q*(k*W x) = 0
    calc
      _ = k * (X.generator W x - q*W x) := by
        unfold SpectrallyNegativeLevy.generator
        ring
      _ = 0 := by rw [hWH,mul_zero]
  have hfAffine : f =ᶠ[𝓝 x] fun z => z-a+divE (W a) (scaleDeriv W a) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    have hz' : a < z := hz
    simp [f,barrierValue,not_lt_of_ge (ha0.trans hz'.le),not_le_of_gt hz']
  have hf1 : deriv f x = 1 := by
    rw [hfAffine.deriv_eq]
    exact (((hasDerivAt_id x).sub_const a).add_const (divE (W a) (scaleDeriv W a))).deriv
  have hf2 : iteratedDeriv 2 f x = 0 := by
    rw [hfAffine.iteratedDeriv_eq]
    simp [iteratedDeriv_succ', deriv_add_const, deriv_sub_const]
  have hDiff2 : X.σ ^ 2 / 2 * iteratedDeriv 2 f x ≤ X.σ ^ 2 / 2 * iteratedDeriv 2 g x := by
    by_cases hBV : X.BoundedVariation
    · simp [hBV.1]
    have hMono' : MonotoneOn (deriv W) (Ioi a) := by
      intro u hu v hv huv
      have hu0 : 0 < u := ha0.trans_lt hu
      have hv0 : 0 < v := ha0.trans_lt hv
      have H := hmono (show u ∈ Ici a from (mem_Ioi.mp hu).le)
        (show v ∈ Ici a from (mem_Ioi.mp hv).le) huv
      simpa [scaleDeriv,hu0.ne',hv0.ne'] using H
    have hNon : 0 ≤ derivWithin (deriv W) (Ioi a) x := hMono'.derivWithin_nonneg
    rw [derivWithin_of_isOpen isOpen_Ioi hx] at hNon
    have hNon2 : 0 ≤ iteratedDeriv 2 W x := by
      simpa only [show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ',iteratedDeriv_one,
        iteratedDeriv_zero] using hNon
    rw [hf2,hg2,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hd.le) hNon2)
  exact ⟨hfI,(generatorResidualComparison q x hq.le f g hfI hgI
    (sub_nonneg.mp hCmp.1) (hf1.trans hg1.symm) hDiff2
    (fun z hz => hCmp.2 (x+z) (by linarith))).trans_eq hgH⟩
