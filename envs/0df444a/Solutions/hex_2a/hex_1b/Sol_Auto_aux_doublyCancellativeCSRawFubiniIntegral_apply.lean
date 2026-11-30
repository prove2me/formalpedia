-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSRawFubiniIntegral_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:17.019115+00:00
-- url     : https://prove2.me/submissions/59399935-3b43-4904-8c9b-ec82e0ffaf28

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ)
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) :
    (∫ r : ℝ, aux_doublyCancellativeCSRawFubiniIntegrand k rho phi F (p, r)) =
      aux_doublyCancellativeCSRawSourceIntegrand k rho phi F p := by
  unfold aux_doublyCancellativeCSRawFubiniIntegrand
    aux_doublyCancellativeCSRawSourceIntegrand aux_singlyCancellativeCSRawA
    aux_singlyCancellativeCSRawB
  change (∫ r : ℝ,
      rho (p.1.1.2 - p.1.1.1,
        coordinateSum p.1.1.1 + p.1.2.1 + coordinateSum p.1.2.2 - p.2) *
        (phi (r - p.1.2.1) *
          aux_singlyCancellativeAProduct (k + 1 + 1) (k + 1) (by omega) (by omega)
            F p.1.1 r p.1.2.2) *
        (phi p.2 *
          aux_singlyCancellativeBProduct (k + 1 + 1) (k + 1) (by omega) (by omega)
            F p.1.1 p.1.2.2)) = _
  rw [integral_mul_const, integral_const_mul]
  ring
end Auto
