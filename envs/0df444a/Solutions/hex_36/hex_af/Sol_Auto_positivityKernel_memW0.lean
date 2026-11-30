-- Prove2me | solution 1 for Auto.positivityKernel_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:18.017975+00:00
-- url     : https://prove2.me/submissions/0a42cde8-789e-4abc-ba01-183c57991613

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_43.hex_4d.Thm_Auto_aux_memW0_positivityKernel

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (_hk : 1 ≤ k) (_hkn : k + 1 ≤ n)
    (rho : KKernel k) (hrho : MemW0 rho) (_hrho_nonneg : ∀ u, 0 ≤ rho u)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (i : Fin (k + 1)) :
    MemW0 (positivityKernel k rho phi i) :=
  aux_memW0_positivityKernel k rho hrho phi hphi i
end Auto
