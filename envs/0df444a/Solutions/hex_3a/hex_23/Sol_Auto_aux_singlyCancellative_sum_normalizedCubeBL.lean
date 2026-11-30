-- Prove2me | solution 1 for Auto.aux_singlyCancellative_sum_normalizedCubeBL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:02:30.161832+00:00
-- url     : https://prove2.me/submissions/38a45107-eebb-4b31-8692-f80f8c632856

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c0.hex_b7.Thm_Auto_aux_singlyCancellative_normalizedCubeBL

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k J : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (rho : Fin J → KKernel k) (hrho : ∀ j, MemW0 (rho j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    (∑ j, cubeBrascampLiebForm n k hk hkn.le
      (aux_singlyCancellativeSliceKernel k (rho j)) (F ⟨k - 1, by omega⟩)) ≤
      ∑ j, (eLpNorm (rho j) 1 volume).toReal := by
  apply Finset.sum_le_sum
  intro j _
  calc
    cubeBrascampLiebForm n k hk hkn.le
        (aux_singlyCancellativeSliceKernel k (rho j)) (F ⟨k - 1, by omega⟩) ≤
        |cubeBrascampLiebForm n k hk hkn.le
          (aux_singlyCancellativeSliceKernel k (rho j))
          (F ⟨k - 1, by omega⟩)| := le_abs_self _
    _ ≤ (eLpNorm (rho j) 1 volume).toReal :=
      aux_singlyCancellative_normalizedCubeBL n k hk hkn (rho j) (hrho j) F hF
end Auto
