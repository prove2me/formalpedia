-- Prove2me | solution 1 for Auto.aux_fourier_diagonal_even_of_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:06:22.251173+00:00
-- url     : https://prove2.me/submissions/2c02cfc5-467d-40a6-b6b7-8deee67862ab

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (Psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hsym : ∀ u, Psi u = Psi (aux_swapTwoLinearIsometry u)) (xi : ℝ) :
    FourierTransform.fourier (fun u => (Psi u : ℂ)) (WithLp.toLp 2 ![-xi, xi]) =
      FourierTransform.fourier (fun u => (Psi u : ℂ)) (WithLp.toLp 2 ![xi, -xi]) := by
  calc
    FourierTransform.fourier (fun u => (Psi u : ℂ)) (WithLp.toLp 2 ![-xi, xi]) =
        FourierTransform.fourier (fun u => (Psi u : ℂ))
          (aux_swapTwoLinearIsometry (WithLp.toLp 2 ![xi, -xi])) := by
            rw [show aux_swapTwoLinearIsometry (WithLp.toLp 2 ![xi, -xi]) =
                WithLp.toLp 2 ![-xi, xi] by
              ext i
              fin_cases i <;>
                simp [aux_swapTwoLinearIsometry, Equiv.piCongrLeft']]
    _ = FourierTransform.fourier ((fun u => (Psi u : ℂ)) ∘ aux_swapTwoLinearIsometry)
          (WithLp.toLp 2 ![xi, -xi]) := by
            exact (Real.fourier_comp_linearIsometry aux_swapTwoLinearIsometry _ _).symm
    _ = FourierTransform.fourier (fun u => (Psi u : ℂ))
          (WithLp.toLp 2 ![xi, -xi]) := by
            apply Real.fourier_congr_ae
            filter_upwards [] with u
            change (Psi (aux_swapTwoLinearIsometry u) : ℂ) = (Psi u : ℂ)
            rw [← hsym u]
end Auto
