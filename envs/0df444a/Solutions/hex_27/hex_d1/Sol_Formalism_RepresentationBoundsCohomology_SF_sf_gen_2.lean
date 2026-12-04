-- Prove2me | solution 2 for Formalism.RepresentationBoundsCohomology.SF.sf_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:46.721467+00:00
-- url     : https://prove2.me/submissions/ac5eb4e9-8af3-40bc-846f-babe24b82fa6

import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Definitions.hex_cd.hex_0b.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TheoremFiveArbitraryGroup
import Definitions.hex_93.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisThirdWithGenerator
import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Theorems.hex_ae.hex_9c.Thm_Formalism_RepresentationBoundsCohomology_SF_cycBc
import Theorems.hex_9e.hex_13.Thm_Formalism_RepresentationBoundsCohomology_SF_galois_theorem_with_generator
import Theorems.hex_3b.hex_90.Thm_Formalism_RepresentationBoundsCohomology_SF_gen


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
theorem _root_.solution : StatGen ∧ StatCycBc ∧ GaloisTheoremWithGenerator := ⟨gen, cycBc, galois_theorem_with_generator⟩
end Formalism.RepresentationBoundsCohomology.SF
