-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.increaseBase_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:30:16.275351+00:00
-- url     : https://prove2.me/submissions/b0d3265b-b1cb-4336-a01c-8e864f20bc86

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_f9.hex_fd.Thm_Auto_aux_gammaGaussian_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) (j : ℤ)
    (x : RealVector γ.k × RealVector γ.k) :
    0 ≤ increaseBase γ hkn i ι j x := by
  unfold increaseBase
  apply mul_nonneg
  · apply mul_nonneg
    · apply Finset.prod_nonneg
      intro q _
      exact Auto.aux_gammaGaussian_nonneg γ q j _
    · exact abs_nonneg _
  · apply Finset.prod_nonneg
    intro q _
    exact Auto.aux_gammaGaussian_nonneg γ q (j - 1) _
end Auto.aux_inductPositiveTerms
