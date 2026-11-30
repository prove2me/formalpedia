-- Prove2me | solution 1 for Auto.aux_real_eq_of_aux_fourierReal_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:43:01.383707+00:00
-- url     : https://prove2.me/submissions/e6d3d04c-6d1a-449f-956a-1b9dcce3fb79

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f g : ℝ → ℝ)
    (hf : MemW0 f) (hg : MemW0 g)
    (hfourierInt : Integrable (fun u => aux_fourierReal g u))
    (hfourier : ∀ u : ℝ, aux_fourierReal f u = aux_fourierReal g u) : f = g := by
  have hfint : Integrable (fun x : ℝ => (f x : ℂ)) :=
    (aux_memW0_integrable_of_addHaar hf).ofReal
  have hgint : Integrable (fun x : ℝ => (g x : ℂ)) :=
    (aux_memW0_integrable_of_addHaar hg).ofReal
  have hfc : Continuous (fun x : ℝ => (f x : ℂ)) :=
    Complex.continuous_ofReal.comp hf.1
  have hgc : Continuous (fun x : ℝ => (g x : ℂ)) :=
    Complex.continuous_ofReal.comp hg.1
  have hFG : FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) =
      FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) := by
    funext u
    rw [← aux_fourierReal_eq_fourier f, ← aux_fourierReal_eq_fourier g]
    exact hfourier u
  have hGFourierInt : Integrable (FourierTransform.fourier (fun x : ℝ => (g x : ℂ))) := by
    apply hfourierInt.congr
    filter_upwards [] with u
    exact aux_fourierReal_eq_fourier g u
  have hFFourierInt : Integrable (FourierTransform.fourier (fun x : ℝ => (f x : ℂ))) := by
    rw [hFG]
    exact hGFourierInt
  have hinvF : FourierTransformInv.fourierInv
      (FourierTransform.fourier (fun x : ℝ => (f x : ℂ))) = fun x => (f x : ℂ) :=
    hfc.fourierInv_fourier_eq hfint hFFourierInt
  have hinvG : FourierTransformInv.fourierInv
      (FourierTransform.fourier (fun x : ℝ => (g x : ℂ))) = fun x => (g x : ℂ) :=
    hgc.fourierInv_fourier_eq hgint hGFourierInt
  have hfgC : (fun x : ℝ => (f x : ℂ)) = fun x => (g x : ℂ) := by
    calc
      (fun x : ℝ => (f x : ℂ)) = FourierTransformInv.fourierInv
          (FourierTransform.fourier (fun x : ℝ => (f x : ℂ))) := hinvF.symm
      _ = FourierTransformInv.fourierInv
          (FourierTransform.fourier (fun x : ℝ => (g x : ℂ))) := by rw [hFG]
      _ = fun x => (g x : ℂ) := hinvG
  funext x
  exact_mod_cast congrFun hfgC x
end Auto
