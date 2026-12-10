-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.T5.tens_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:14:12.566715+00:00
-- url     : https://prove2.me/submissions/bd1fe179-af3a-4f3c-91ab-61424014af9f

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight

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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.T5
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.PairMembershipBlocks
variable {σ τ Kf : Type} [Field Kf]
namespace Formalism.MainNotions.PairMembershipBlocks.T5
theorem _root_.solution (A A' : MvPolynomial σ Kf) (G : MvPolynomial τ Kf) :
    tens (A + A') G = tens A G + tens A' G :=
  sumSupp_add (tensH G) A A'
end Formalism.MainNotions.PairMembershipBlocks.T5
