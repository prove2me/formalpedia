-- Prove2me | solution 1 for Auto.aux_reductionGaussianTerm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:55:46.187082+00:00
-- url     : https://prove2.me/submissions/a2de6bbd-ae65-4f0f-ad51-eb3221a25d1a

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_cd.hex_ef.Thm_Auto_aux_reduction_CincreaseDataGaussianExpansion_nonneg
public import Theorems.hex_4f.hex_aa.Thm_Auto_aux_reductionGaussianSum_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (N : ℕ) (j : ℤ) (x : RealVector 1 × RealVector 1) :
    0 ≤ aux_reductionGaussianTerm D h w N j x := by
  unfold aux_reductionGaussianTerm
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg aux_reduction_CincreaseDataGaussianExpansion_nonneg
        (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (by norm_num) _))
    (aux_reductionGaussianSum_nonneg D h w _ j x)
end Auto
