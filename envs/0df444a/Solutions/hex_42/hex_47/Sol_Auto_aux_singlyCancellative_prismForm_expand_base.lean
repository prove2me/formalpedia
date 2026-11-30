-- Prove2me | solution 1 for Auto.aux_singlyCancellative_prismForm_expand_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:14:19.326821+00:00
-- url     : https://prove2.me/submissions/b6fb9736-7e45-4885-85c5-d583f0432a53

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_9f.hex_b9.Thm_Auto_aux_measurable_singlyCancellativeOriginalIntegrand
public import Theorems.hex_3a.hex_73.Thm_Auto_aux_singlyCancellative_prismForm_expand_original
public import Theorems.hex_41.hex_9d.Thm_Auto_aux_singlyCancellativeOriginalIntegral_eq_baseIntegral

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
      ∑ j, ∫ p : (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))),
        aux_singlyCancellativeBaseIntegrand n k hk hkn (rho j) (phi j) F p := by
  rw [aux_singlyCancellative_prismForm_expand_original n k J hJ hk hkn rho phi hrho hphi F]
  apply Finset.sum_congr rfl
  intro j _
  exact aux_singlyCancellativeOriginalIntegral_eq_baseIntegral n k hk hkn (rho j) (phi j) F
    (aux_measurable_singlyCancellativeOriginalIntegrand n k hk hkn
      (rho j) (hrho j) (phi j) (hphi j) F).aestronglyMeasurable
end Auto
