-- Prove2me | solution 1 for Auto.aux_uniPairA_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:53:30.877563+00:00
-- url     : https://prove2.me/submissions/ae8448b6-1a59-45b2-95f9-3265184f2bcb

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_da.hex_a1.Thm_Auto_aux_uniPairProfile_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : Function.support aux_uniPairA ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro x hx
  by_contra hnot
  have hprofile : aux_uniPairProfile x = 0 := by
    by_contra hne
    exact hnot (aux_uniPairProfile_support hne)
  have hphase : aux_uniPairPhase x = Real.pi / 2 := by
    rw [aux_uniPairPhase, hprofile]
    ring
  simp only [Function.mem_support, aux_uniPairA] at hx
  norm_cast at hx
  rw [aux_uniPairAReal, hphase, Real.cos_pi_div_two] at hx
  exact hx rfl
end Auto
