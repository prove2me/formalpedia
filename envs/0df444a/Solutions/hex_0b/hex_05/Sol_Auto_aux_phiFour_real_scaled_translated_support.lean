-- Prove2me | solution 1 for Auto.aux_phiFour_real_scaled_translated_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:31.868171+00:00
-- url     : https://prove2.me/submissions/d54e5f67-61b5-4e3c-8303-84efbed25a9e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_ef.hex_88.Thm_Auto_aux_thetaPrimitive_fourier_complex_const_mul
public import Theorems.hex_4e.hex_98.Thm_Auto_aux_phiFour_fourier_translate

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (c a : ℝ) (f : ℝ → ℝ) (s : Set ℝ)
    (hs : Function.support
      (FourierTransform.fourier (fun x : ℝ => (f x : ℂ))) ⊆ s) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => ((c * f (x - a) : ℝ) : ℂ))) ⊆ s := by
  intro xi hmem
  by_contra hxi
  apply Function.mem_support.mp hmem
  rw [show (fun x : ℝ => ((c * f (x - a) : ℝ) : ℂ)) =
      fun x : ℝ => (c : ℂ) * (f (x - a) : ℂ) by
        funext x
        push_cast
        ring,
    aux_thetaPrimitive_fourier_complex_const_mul,
    aux_phiFour_fourier_translate (fun x : ℝ => (f x : ℂ)) a xi]
  have hzero : FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) xi = 0 :=
    Function.notMem_support.mp (fun hx => hxi (hs hx))
  rw [hzero]
  simp
end Auto
