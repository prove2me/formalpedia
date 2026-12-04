-- Prove2me | solution 2 for Formalism.RepresentationBoundsCohomology.SF.sf_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:59.446984+00:00
-- url     : https://prove2.me/submissions/8f1bd3b6-e0f6-46c9-867b-5d31edfa6a0f

import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Definitions.hex_cd.hex_0b.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TheoremFiveArbitraryGroup
import Definitions.hex_93.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisThirdWithGenerator
import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Theorems.hex_a7.hex_8e.Thm_Formalism_RepresentationBoundsCohomology_SF_theorem_five_arbitrary_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution : SplittingTheoremArbitraryGroup := theorem_five_arbitrary_group
end Formalism.RepresentationBoundsCohomology.SF
