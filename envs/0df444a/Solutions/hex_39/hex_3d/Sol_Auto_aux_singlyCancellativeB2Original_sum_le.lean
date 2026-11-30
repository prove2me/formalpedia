-- Prove2me | solution 1 for Auto.aux_singlyCancellativeB2Original_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:00.934391+00:00
-- url     : https://prove2.me/submissions/a7e4d283-90eb-4a41-80b1-4b4bb3d23459

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_3a.hex_23.Thm_Auto_aux_singlyCancellative_sum_normalizedCubeBL
public import Theorems.hex_14.hex_dc.Thm_Auto_aux_singlyCancellativeB2Original_sum_eq_cubeForm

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
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    (∑ j : Fin J, ∫ p : (RealVector k × RealVector k) ×
        (ℝ × RealVector (n - k)),
      aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le (rho j)
        (F ⟨k - 1, by omega⟩) p) ≤
      ∑ j : Fin J, (eLpNorm (rho j) 1 volume).toReal := by
  rw [aux_singlyCancellativeB2Original_sum_eq_cubeForm n k J hk hkn rho hrho F]
  exact aux_singlyCancellative_sum_normalizedCubeBL n k J hk hkn rho hrho F hF
end Auto
