-- Prove2me | solution 1 for Auto.aux_singlyCancellative_prismForm_eq_rawPairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:21:38.567685+00:00
-- url     : https://prove2.me/submissions/ad3bd625-31b0-4a03-8b3c-3b01a7f324ff

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_42.hex_47.Thm_Auto_aux_singlyCancellative_prismForm_expand_base
public import Theorems.hex_1b.hex_0a.Thm_Auto_aux_singlyCancellativeBaseIntegral_eq_rawPairing

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n k hk hkn (singlyCancellativeKernel k J rho phi)
      (fun i x => F i x) =
    ∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace n k,
      aux_singlyCancellativeCSRawR n k (rho j) p *
        aux_singlyCancellativeCSRawA n k hk hkn (phi j) F p *
          aux_singlyCancellativeCSRawB n k hk hkn F p := by
  rw [aux_singlyCancellative_prismForm_expand_base n k J hJ hk hkn rho phi hrho hphi F]
  apply Finset.sum_congr rfl
  intro j _
  exact aux_singlyCancellativeBaseIntegral_eq_rawPairing n k hk hkn
    (rho j) (hrho j) (phi j) (hphi j) F
end Auto
