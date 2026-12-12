-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.restSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:42:27.217439+00:00
-- url     : https://prove2.me/submissions/9ee87408-1eaf-47ab-8c62-a689f1118a80

import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_1b.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_PlMonPsiExpPAdd
import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Theorems.hex_dc.hex_c0.Thm_Formalism_MainNotions_NormalSetCounting_restSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.NormalSetCounting
  Formalism.MainNotions.TraceSpectra
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution : RestSpec := Formalism.MainNotions.NormalSetCounting.restSpec
end Formalism.MainNotions.PairMembershipBlocks
