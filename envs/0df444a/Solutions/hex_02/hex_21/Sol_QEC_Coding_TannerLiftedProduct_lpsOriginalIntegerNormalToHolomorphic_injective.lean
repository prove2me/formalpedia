-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalToHolomorphic_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T09:01:14.104367+00:00
-- url     : https://prove2.me/submissions/02a73a54-e540-45bc-9716-b518306eee26

import Definitions.hex_27.hex_ac.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalHeckePullback
import Definitions.hex_7d.hex_87.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerAffineModel
import Definitions.hex_29.hex_a1.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeKronecker
import Definitions.hex_74.hex_75.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegralFricke
import Definitions.hex_5f.hex_86.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerLevelMorphism
import Definitions.hex_0a.hex_39.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeIntegralHeckeRelation

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped UpperHalfPlane MatrixGroups
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (N : ℕ) (hN : 0 < N) :
    Function.Injective (lpsOriginalIntegerNormalToHolomorphic N hN) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact h
end QEC.Coding.TannerLiftedProduct
