-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.tunedSheaf_mul_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:57:26.496914+00:00
-- url     : https://prove2.me/submissions/86c27291-7470-419b-bcff-402d9ea90160

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_31.hex_77.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedIdealPowers
import Definitions.hex_42.hex_74.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedIdealSheaf
import Definitions.hex_e9.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheafLcm
import Theorems.hex_bd.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_dvd_lcmUpTo
import Theorems.hex_bb.hex_67.Thm_FunctorialResolution_EmbeddedResolution_lcmUpTo_pos
import Theorems.hex_5c.hex_95.Thm_FunctorialResolution_EmbeddedResolution_tunedIdeal_mul_eq_tunedIdeal_add
import Theorems.hex_37.hex_3b.Thm_FunctorialResolution_EmbeddedResolution_tunedSheaf_ideal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.tunedSheaf_ideal



set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution : TunedSheafMulEqAdd.{u} := by
  intro k hk hchar hnoeth X p hsmooth hft I m hm hmax r t ht
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, tunedSheaf_ideal, tunedSheaf_ideal,
    tunedSheaf_ideal]
  exact @tunedIdeal_mul_eq_tunedIdeal_add k _ _ _ (sectionsAlgebra k p U.1) (I.ideal U) m (lcmUpTo m)
    (lcmUpTo_pos m) (fun w hw1 hw2 => dvd_lcmUpTo m w hw1 hw2) r t ht
end FunctorialResolution.EmbeddedResolution
