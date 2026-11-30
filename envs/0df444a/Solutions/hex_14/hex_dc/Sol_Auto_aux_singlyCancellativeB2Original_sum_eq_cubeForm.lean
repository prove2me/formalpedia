-- Prove2me | solution 1 for Auto.aux_singlyCancellativeB2Original_sum_eq_cubeForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:56.62496+00:00
-- url     : https://prove2.me/submissions/aa35c497-7d2a-4a1d-9061-346e6450145e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_18.hex_8c.Thm_Auto_aux_integrable_singlyCancellativeB2OriginalIntegrand
public import Theorems.hex_58.hex_78.Thm_Auto_aux_singlyCancellativeB2Original_eq_cubeForm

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
    (n k J : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (rho : Fin J → KKernel k) (hrho : ∀ j, MemW0 (rho j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    (∑ j : Fin J, ∫ p : (RealVector k × RealVector k) ×
        (ℝ × RealVector (n - k)),
      aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le (rho j)
        (F ⟨k - 1, by omega⟩) p) =
      ∑ j : Fin J, cubeBrascampLiebForm n k hk hkn.le
        (aux_singlyCancellativeSliceKernel k (rho j))
        (F ⟨k - 1, by omega⟩) := by
  apply Finset.sum_congr rfl
  intro j _
  exact aux_singlyCancellativeB2Original_eq_cubeForm n k hk hkn (rho j)
    (F ⟨k - 1, by omega⟩)
    (aux_integrable_singlyCancellativeB2OriginalIntegrand n k hk hkn
      (rho j) (hrho j) (F ⟨k - 1, by omega⟩))
end Auto
