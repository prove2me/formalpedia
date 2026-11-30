-- Prove2me | solution 1 for Auto.aux_fourierInv_translate_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:13:40.717335+00:00
-- url     : https://prove2.me/submissions/671a836c-63f8-49d1-83c1-89b5f8df8e88

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (f : ℝ → ℂ) (hf : Integrable f) (x y : ℝ) :
    FourierTransformInv.fourierInv f (x + y) - FourierTransformInv.fourierInv f x =
      FourierTransformInv.fourierInv
        (fun xi => f xi * ((𝐞 (xi * y) : ℂ) - 1)) x := by
  let phaseCoeff : ℝ → ℂ := fun t => 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)
  let phase : ℝ → ℝ → ℂ := fun t xi => Complex.exp (phaseCoeff t * (xi : ℂ))
  let phaseDiff : ℝ → ℝ → ℂ := fun t xi => phase t xi - 1
  have hphaseCont (t : ℝ) : ContDiff ℝ ⊤ (phase t) := by
    unfold phase
    apply Complex.contDiff_exp.comp
    simpa only [Complex.ofRealCLM_apply, smul_eq_mul] using
      (Complex.ofRealCLM.contDiff.const_smul (phaseCoeff t))
  have hphaseNorm (t xi : ℝ) : ‖phase t xi‖ = 1 := by
    unfold phase phaseCoeff
    have h : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) * (xi : ℂ) =
        ((2 * Real.pi * xi * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hphaseMul (u v xi : ℝ) : phase (u + v) xi = phase u xi * phase v xi := by
    unfold phase phaseCoeff
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphaseChar (t xi : ℝ) : phase t xi = (𝐞 (xi * t) : ℂ) := by
    unfold phase phaseCoeff
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  have hphaseInt (t : ℝ) : Integrable (fun xi => phase t xi * f xi) := by
    rw [← integrable_norm_iff]
    · simpa only [norm_mul, hphaseNorm, one_mul] using hf.norm
    · exact (hphaseCont t).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  rw [Real.fourierInv_eq', Real.fourierInv_eq', Real.fourierInv_eq']
  simp only [smul_eq_mul]
  have hphase (t xi : ℝ) :
      Complex.exp ((↑(2 * Real.pi * ⟪xi, t⟫) : ℂ) * Complex.I) = phase t xi := by
    rw [Real.inner_apply]
    unfold phase phaseCoeff
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  have hphaseDiff (xi : ℝ) : (𝐞 (xi * y) : ℂ) - 1 = phaseDiff y xi := by
    unfold phaseDiff
    rw [hphaseChar]
  simp_rw [hphaseDiff]
  change
    (∫ xi : ℝ, phase (x + y) xi * f xi) - ∫ xi : ℝ, phase x xi * f xi =
      ∫ xi : ℝ, phase x xi * (f xi * phaseDiff y xi)
  rw [← integral_sub (hphaseInt (x + y)) (hphaseInt x)]
  apply integral_congr_ae
  filter_upwards [] with xi
  rw [hphaseMul]
  unfold phaseDiff
  ring
end Auto
