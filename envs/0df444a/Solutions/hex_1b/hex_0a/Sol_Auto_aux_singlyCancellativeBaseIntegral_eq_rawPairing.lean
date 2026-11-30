-- Prove2me | solution 1 for Auto.aux_singlyCancellativeBaseIntegral_eq_rawPairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:14:46.181596+00:00
-- url     : https://prove2.me/submissions/89799b49-84fa-493b-8253-ab2c95678136

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_1b.hex_34.Thm_Auto_aux_measurePreserving_singlyCancellativeCSFubiniReorder
public import Theorems.hex_b4.hex_9e.Thm_Auto_aux_singlyCancellativeCSFubiniIntegrand_comp_reorder
public import Theorems.hex_78.hex_47.Thm_Auto_aux_singlyCancellativeCSRawIntegral_apply
public import Theorems.hex_ce.hex_a7.Thm_Auto_aux_integrable_singlyCancellativeCSFubiniIntegrand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    (∫ p : (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))),
      aux_singlyCancellativeBaseIntegrand n k hk hkn rho phi F p) =
    ∫ p : aux_singlyCancellativeCSPairingSpace n k,
      aux_singlyCancellativeCSRawR n k rho p *
        aux_singlyCancellativeCSRawA n k hk hkn phi F p *
          aux_singlyCancellativeCSRawB n k hk hkn F p := by
  let H := aux_singlyCancellativeCSFubiniIntegrand n k hk hkn rho phi F
  have hH : Integrable H := aux_integrable_singlyCancellativeCSFubiniIntegrand n k hk hkn
    rho hrho phi hphi F
  calc
    (∫ p : (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))),
        aux_singlyCancellativeBaseIntegrand n k hk hkn rho phi F p) =
      ∫ p : (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))),
        H (aux_singlyCancellativeCSFubiniReorder n k p) := by
          apply integral_congr_ae
          filter_upwards [] with p
          exact congrFun
            (aux_singlyCancellativeCSFubiniIntegrand_comp_reorder n k hk hkn rho phi F).symm p
    _ = ∫ q : aux_singlyCancellativeCSPairingSpace n k × ℝ, H q :=
      (aux_measurePreserving_singlyCancellativeCSFubiniReorder n k).integral_comp' H
    _ = ∫ p : aux_singlyCancellativeCSPairingSpace n k, ∫ r : ℝ, H (p, r) := by
      simpa only [Measure.volume_eq_prod] using integral_prod H hH
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with p
      exact aux_singlyCancellativeCSRawIntegral_apply n k hk hkn rho phi F p
end Auto
