-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Lemmas.generic_frames_cyclic_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:46.935853+00:00
-- url     : https://prove2.me/submissions/291ee588-9369-4630-9882-4150039a0162

import Definitions.hex_7b.hex_29.Def_Formalism_PeriodIntegrals_NablaSpans_ExpansionCoeffValuationGe
import Definitions.hex_0b.hex_fd.Def_Formalism_PeriodIntegrals_NablaSpans_MinorProdSpanHasCompl
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_a2.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MinorSpanCompl
import Definitions.hex_8a.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_WeightFramesOfSubgroupFrames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Lemmas
namespace Formalism.MainNotions.DIV.Lemmas
theorem _root_.solution (h : CutKW.KW) : Formalism.MainNotions.product_zeroth_first_parts.Conclusion4 := by
  intro l _ d _ N0 N1 nu Th B
  exact h (ZMod d) l N0 N1 nu Th B
end Formalism.MainNotions.DIV.Lemmas
