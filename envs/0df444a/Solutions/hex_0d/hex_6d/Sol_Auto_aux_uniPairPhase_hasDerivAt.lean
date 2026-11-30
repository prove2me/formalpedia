-- Prove2me | solution 1 for Auto.aux_uniPairPhase_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:49.536735+00:00
-- url     : https://prove2.me/submissions/1f12e171-2016-440a-8e38-fcef3be135bd

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_b5.hex_7f.Thm_Auto_aux_uniPairProfile_iteratedDeriv_hasDerivAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    HasDerivAt aux_uniPairPhase (aux_uniPairPhaseOne x) x := by
  have hprofile : HasDerivAt aux_uniPairProfile
      (iteratedDeriv 1 aux_uniPairProfile x) x := by
    simpa only [iteratedDeriv_zero] using aux_uniPairProfile_iteratedDeriv_hasDerivAt 0 x
  have hmain : HasDerivAt
      (fun y : ℝ => -(Real.pi / 2) * aux_uniPairProfile y + Real.pi / 2)
      (aux_uniPairPhaseOne x) x := by
    change HasDerivAt
      (fun y : ℝ => -(Real.pi / 2) * aux_uniPairProfile y + Real.pi / 2)
      (-(Real.pi / 2) * iteratedDeriv 1 aux_uniPairProfile x) x
    exact (hprofile.const_mul (-(Real.pi / 2))).add_const (Real.pi / 2)
  convert hmain using 1
  ext y
  simp only [aux_uniPairPhase]
  ring
end Auto
