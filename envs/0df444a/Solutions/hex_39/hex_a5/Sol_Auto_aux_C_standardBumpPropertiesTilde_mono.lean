-- Prove2me | solution 1 for Auto.aux_C_standardBumpPropertiesTilde_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:23.418134+00:00
-- url     : https://prove2.me/submissions/8bb6e5ad-635c-46e8-9198-f4718a083166

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m k N : ℕ) (hk : k ≤ N) :
    C_standardBumpPropertiesTilde m k ≤ C_standardBumpPropertiesTilde m N := by
  rw [C_standardBumpPropertiesTilde, C_standardBumpPropertiesTilde]
  apply pow_le_pow_right₀ (by norm_num)
  have hsq : k ^ 2 ≤ N ^ 2 := by
    exact pow_le_pow_left' hk 2
  omega
end Auto
