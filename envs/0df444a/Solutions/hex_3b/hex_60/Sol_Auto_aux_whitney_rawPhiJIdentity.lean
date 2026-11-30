-- Prove2me | solution 1 for Auto.aux_whitney_rawPhiJIdentity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:17:00.951468+00:00
-- url     : https://prove2.me/submissions/fdf580c4-2363-4bfa-9fcf-0bf73749c2da

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_34.hex_33.Thm_Auto_aux_planeFourier_eq_fourierPlane
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (phi0 phi1 : SchwartzMap ℝ ℝ) (Psi : WhitneyKernelData)
    (psi : SchwartzMap ℝ ℝ)
    (hpsi : ∀ z : ℝ,
      FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) z ^ 2 =
        2 * (FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ))
              ((2 : ℝ) ^ (-5 : ℤ) * z) -
          FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ))
              ((2 : ℝ) ^ (5 : ℤ) * z)) ^ 2 -
          FourierTransform.fourier
            (fun x : EuclideanSpace ℝ (Fin 2) => (Psi.kernel_schwartz x : ℂ))
            (WithLp.toLp 2 ![z, -z]))
    (z : ℝ) :
    aux_fourierReal psi z ^ 2 =
      2 * (aux_fourierReal phi0 ((2 : ℝ) ^ (-5 : ℤ) * z) -
        aux_fourierReal phi1 ((2 : ℝ) ^ (5 : ℤ) * z)) ^ 2 -
        aux_fourierPlane Psi.kernel (z, -z) := by
  rw [aux_fourierReal_eq_fourier, aux_fourierReal_eq_fourier,
    aux_fourierReal_eq_fourier]
  rw [hpsi]
  have hcoord : FourierTransform.fourier
      (fun x : EuclideanSpace ℝ (Fin 2) => (Psi.kernel_schwartz x : ℂ))
      (WithLp.toLp 2 ![z, -z]) = aux_fourierPlane Psi.kernel (z, -z) := by
    calc
      FourierTransform.fourier
          (fun x : EuclideanSpace ℝ (Fin 2) => (Psi.kernel_schwartz x : ℂ))
          (WithLp.toLp 2 ![z, -z]) =
          aux_planeFourier Psi.kernel (WithLp.toLp 2 ![z, -z]) := by
            unfold aux_planeFourier
            apply congrArg (fun f : EuclideanSpace ℝ (Fin 2) → ℂ =>
              FourierTransform.fourier f (WithLp.toLp 2 ![z, -z]))
            funext x
            rw [Psi.kernel_schwartz_eq]
      _ = aux_fourierPlane Psi.kernel (z, -z) :=
        aux_planeFourier_eq_fourierPlane Psi.kernel z (-z)
  rw [hcoord]
end Auto
