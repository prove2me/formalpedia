-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_T_tilde_fourier_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:48.213493+00:00
-- url     : https://prove2.me/submissions/481a2668-d1b2-4491-abe4-3324036666cb

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_96.hex_bb.Thm_Auto_aux_thetaPrimitive_tilde_integrable
public import Theorems.hex_70.hex_52.Thm_Auto_aux_thetaPrimitive_x_theta_integrable
public import Theorems.hex_7e.hex_bd.Thm_Auto_aux_thetaPrimitive_tilde_fourier_support
public import Theorems.hex_b9.hex_63.Thm_Auto_aux_thetaPrimitive_fourier_add_of_integrable
public import Theorems.hex_b5.hex_6f.Thm_Auto_aux_thetaPrimitive_x_theta_fourier_zero_of_not_annulus
public import Theorems.hex_77.hex_8b.Thm_Auto_aux_thetaPrimitive_T_tilde_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) x : ℂ))) ⊆
      aux_frequencyAnnulus := by
  intro xi hmem
  by_contra hxi
  apply Function.mem_support.mp hmem
  rw [aux_thetaPrimitive_T_tilde_eq]
  dsimp
  have hsum : (fun x : ℝ =>
      ((windowBasedBumpFunctions.thetaTilde b x +
        x * windowBasedBumpFunctions.theta b x : ℝ) : ℂ)) =
      fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ) +
        ((x * windowBasedBumpFunctions.theta b x : ℝ) : ℂ) := by
    funext x
    push_cast
    ring
  rw [hsum]
  exact (aux_thetaPrimitive_fourier_add_of_integrable _ _
    (aux_thetaPrimitive_tilde_integrable b).ofReal
    (aux_thetaPrimitive_x_theta_integrable b).ofReal xi).trans (by
      have hA : FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi = 0 :=
        Function.notMem_support.mp (fun h =>
          hxi (aux_thetaPrimitive_tilde_fourier_support b h))
      have hB := aux_thetaPrimitive_x_theta_fourier_zero_of_not_annulus b xi hxi
      have hB' : FourierTransform.fourier
          (fun x : ℝ => ((x * windowBasedBumpFunctions.theta b x : ℝ) : ℂ)) xi = 0 := by
        have heq : (fun x : ℝ => (x : ℂ) *
            (windowBasedBumpFunctions.theta b x : ℂ)) =
            fun x : ℝ => ((x * windowBasedBumpFunctions.theta b x : ℝ) : ℂ) := by
          funext x
          push_cast
          ring
        rw [heq] at hB
        exact hB
      change FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi +
        FourierTransform.fourier
          (fun x : ℝ => ((x * windowBasedBumpFunctions.theta b x : ℝ) : ℂ)) xi = 0
      rw [hA, hB']
      simp)
end Auto
