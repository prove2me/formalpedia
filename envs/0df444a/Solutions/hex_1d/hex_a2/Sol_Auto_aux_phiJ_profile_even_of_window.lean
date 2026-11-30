-- Prove2me | solution 1 for Auto.aux_phiJ_profile_even_of_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:08.460338+00:00
-- url     : https://prove2.me/submissions/f96c5fa3-fbda-4636-911b-a407613aedb4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_be.hex_97.Thm_Auto_aux_phiJ_fourier_neg_conj

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) (xi : ℝ) :
    aux_phiJ_profile phi (-xi) = aux_phiJ_profile phi xi := by
  rw [aux_phiJ_profile, aux_phiJ_fourier_neg_conj]
  rcases hwin.2.1 xi with ⟨r, hr, hEq⟩
  rw [hEq]
  simp
end Auto
