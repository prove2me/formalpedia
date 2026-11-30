-- Prove2me | solution 1 for Auto.aux_gaussianDominationCombined_of_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:06.3428+00:00
-- url     : https://prove2.me/submissions/e290fd19-4d16-4506-ba62-71824a83f531

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c6.hex_3a.Thm_Auto_aux_multiplierIndex_cases

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (i : Fin γ.k)
    (hpositive : ∀ ι : MultiplierIndex γ,
      0 < ι.1.1 → ι.1.2 = 0 →
        aux_GaussianDominationConclusion γ hkn i ι C_gaussianDominationCombined)
    (hnegative : ∀ ι : MultiplierIndex γ,
      ι.1.1 < 0 → ι.1.2 = 0 →
        aux_GaussianDominationConclusion γ hkn i ι C_gaussianDominationCombined)
    (hzero : ∀ ι : MultiplierIndex γ,
      ι.1.1 = 0 → ι.1.2.natAbs ≤ geometricDelta γ →
        aux_GaussianDominationConclusion γ hkn i ι C_gaussianDominationCombined) :
    ∀ ι : MultiplierIndex γ,
      aux_GaussianDominationConclusion γ hkn i ι C_gaussianDominationCombined := by
  intro ι
  rcases aux_multiplierIndex_cases γ ι with hι | hι | hι
  · exact hpositive ι hι.1 hι.2
  · exact hnegative ι hι.1 hι.2
  · exact hzero ι hι.1 hι.2
end Auto
