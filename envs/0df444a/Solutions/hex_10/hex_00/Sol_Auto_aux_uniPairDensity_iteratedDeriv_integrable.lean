-- Prove2me | solution 1 for Auto.aux_uniPairDensity_iteratedDeriv_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:55:59.691131+00:00
-- url     : https://prove2.me/submissions/ce1289e7-070e-4c73-be0e-0970b9946e19

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_5a.hex_c0.Thm_Auto_aux_uniPairDensity_compact
public import Theorems.hex_fe.hex_6a.Thm_Auto_aux_standardBumpFiniteDensity_four_contDiff


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (m : ℕ) (hm : m ≤ 3) :
    Integrable (iteratedDeriv m aux_uniPairDensity) := by
  have hcont : Continuous (iteratedDeriv m aux_uniPairDensity) :=
    aux_standardBumpFiniteDensity_four_contDiff.continuous_iteratedDeriv m (by
      exact_mod_cast hm)
  have hcompact : HasCompactSupport (iteratedDeriv m aux_uniPairDensity) := by
    interval_cases m
    · simpa only [iteratedDeriv_zero] using aux_uniPairDensity_compact
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        aux_uniPairDensity_compact.deriv
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        aux_uniPairDensity_compact.deriv.deriv
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        aux_uniPairDensity_compact.deriv.deriv.deriv
  exact hcont.integrable_of_hasCompactSupport hcompact
end Auto
