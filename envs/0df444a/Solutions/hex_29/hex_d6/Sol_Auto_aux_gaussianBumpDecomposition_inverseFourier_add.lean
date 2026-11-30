-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_inverseFourier_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:05:51.262032+00:00
-- url     : https://prove2.me/submissions/08028902-2355-4889-a49c-489ba2d72199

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
theorem _root_.solution (f g : ℝ → ℂ) (hf : Integrable f)
    (hg : Integrable g) :
    FourierTransformInv.fourierInv (f + g) =
      FourierTransformInv.fourierInv f + FourierTransformInv.fourierInv g := by
  funext x
  have hphaseCont : Continuous (fun xi : ℝ => 𝐞 ⟪xi, x⟫) := by
    apply Real.continuous_fourierChar.comp
    fun_prop
  have hphaseInt {u : ℝ → ℂ} (hu : Integrable u) :
      Integrable (fun xi : ℝ => 𝐞 ⟪xi, x⟫ • u xi) := by
    rw [← integrable_norm_iff]
    · simpa only [Circle.norm_smul] using hu.norm
    · exact hphaseCont.aestronglyMeasurable.smul hu.aestronglyMeasurable
  rw [Real.fourierInv_eq]
  change (∫ xi : ℝ, 𝐞 ⟪xi, x⟫ • (f + g) xi) =
    FourierTransformInv.fourierInv f x + FourierTransformInv.fourierInv g x
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  rw [← integral_add (hphaseInt hf) (hphaseInt hg)]
  apply integral_congr_ae
  filter_upwards [] with xi
  rw [Pi.add_apply, smul_add]
end Auto
