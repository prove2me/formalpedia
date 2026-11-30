-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_four_second_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:15:05.535617+00:00
-- url     : https://prove2.me/submissions/314ea3f1-6000-40cb-9deb-b816ee9879d7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_0a.hex_0a.Thm_Auto_aux_intervalDifferenceQuotient_le_of_lipschitz
public import Theorems.hex_6d.hex_c4.Thm_Auto_aux_standardBumpFiniteDensity_three_deriv_lipschitz_sharp
public import Theorems.hex_5d.hex_73.Thm_Auto_aux_standardBumpFiniteDensity_four_second_deriv_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    |deriv (deriv (aux_standardBumpFiniteDensity 4)) x| ≤ 128 := by
  rw [aux_standardBumpFiniteDensity_four_second_deriv_eq]
  exact aux_intervalDifferenceQuotient_le_of_lipschitz
    (deriv (aux_standardBumpFiniteDensity 3)) 128 (aux_standardBumpRadius 3) x
    (aux_standardBumpRadius_pos _) aux_standardBumpFiniteDensity_three_deriv_lipschitz_sharp
end Auto
