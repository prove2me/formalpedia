-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.sf_abs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:51:42.523335+00:00
-- url     : https://prove2.me/submissions/bc087803-9396-4b86-a590-3590e0433533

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
theorem solution : SplittingTheoremArbitraryGroup := by
  exact theorem_five_arbitrary_group
