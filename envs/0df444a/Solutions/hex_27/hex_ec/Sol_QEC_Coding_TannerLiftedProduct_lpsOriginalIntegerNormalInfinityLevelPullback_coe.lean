-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalInfinityLevelPullback_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T03:56:56.521975+00:00
-- url     : https://prove2.me/submissions/ea10517e-f629-4897-8fcd-a83d3c0c1118

import Definitions.hex_27.hex_ac.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalHeckePullback
import Definitions.hex_f5.hex_10.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModelFunctionField
import Definitions.hex_5f.hex_86.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerLevelMorphism
import Theorems.hex_bd.hex_d5.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRationalLevelInclusion_coe

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped UpperHalfPlane MatrixGroups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N M : ℕ) [NeZero N] [NeZero M] (hNM : N ∣ M) (h4N : 4 ∣ N)
    (hN : 0 < N) (hM : 0 < M) (x : lpsOriginalIntegerNormalInfinityChart N hN) :
    (((lpsOriginalIntegerNormalInfinityLevelPullback N M hNM h4N hN hM x :
      lpsOriginalIntegerNormalInfinityChart M hM) :
      lpsOriginalGeneratedFunctionFieldQ M hM) : LPSOriginalHolomorphicFractionField) =
      ((x : lpsOriginalGeneratedFunctionFieldQ N hN) :
        LPSOriginalHolomorphicFractionField) := by
  exact lpsOriginalRationalLevelInclusion_coe N M hNM h4N hN hM
    (x : lpsOriginalGeneratedFunctionFieldQ N hN)
end QEC.Coding.TannerLiftedProduct
