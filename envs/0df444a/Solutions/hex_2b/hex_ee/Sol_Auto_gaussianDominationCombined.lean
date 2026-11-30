-- Prove2me | solution 1 for Auto.gaussianDominationCombined
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:17:34.520143+00:00
-- url     : https://prove2.me/submissions/3865c385-07c5-4ea0-8107-3125c8a90ee1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_65.hex_c9.Thm_Auto_gaussDominationConstant
public import Theorems.hex_91.hex_98.Thm_Auto_aux_GaussianDominationConclusion_mono
public import Theorems.hex_c6.hex_3a.Thm_Auto_aux_multiplierIndex_cases
public import Theorems.hex_54.hex_4c.Thm_Auto_gaussDominationCase1
public import Theorems.hex_a2.hex_70.Thm_Auto_gaussDominationCase2
public import Theorems.hex_e5.hex_52.Thm_Auto_gaussDominationCase3

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) :
    ∀ ι : MultiplierIndex γ,
      aux_GaussianDominationConclusion γ hkn i ι C_gaussianDominationCombined := by
  have hcommon :
      max C_gaussDominationCase1 (max C_gaussDominationCase2 C_gaussDominationCase3) ≤
        C_gaussianDominationCombined := gaussDominationConstant.2.2.2
  have hcase1 : C_gaussDominationCase1 ≤ C_gaussianDominationCombined :=
    (le_max_left _ _).trans hcommon
  have hcase2 : C_gaussDominationCase2 ≤ C_gaussianDominationCombined :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hcommon)
  have hcase3 : C_gaussDominationCase3 ≤ C_gaussianDominationCombined :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hcommon)
  intro ι
  rcases aux_multiplierIndex_cases γ ι with hι | hι | hι
  · exact aux_GaussianDominationConclusion_mono γ hkn i ι hcase1
      (gaussDominationCase1 γ hkn i ι hι.1 hι.2)
  · exact aux_GaussianDominationConclusion_mono γ hkn i ι hcase2
      (gaussDominationCase2 γ hkn i ι hι.1 hι.2)
  · exact aux_GaussianDominationConclusion_mono γ hkn i ι hcase3
      (gaussDominationCase3 γ hkn i ι hι.1 hι.2)
end Auto
