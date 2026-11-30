-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Lemmas.weight_frames_of_subgroup_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:53.344883+00:00
-- url     : https://prove2.me/submissions/448c9d21-33a2-49f3-af0b-f7886efdfda6

import Definitions.hex_7b.hex_29.Def_Formalism_PeriodIntegrals_NablaSpans_ExpansionCoeffValuationGe
import Definitions.hex_0b.hex_fd.Def_Formalism_PeriodIntegrals_NablaSpans_MinorProdSpanHasCompl
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_a2.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MinorSpanCompl
import Definitions.hex_8a.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_WeightFramesOfSubgroupFrames
import Theorems.hex_d9.hex_e8.Thm_Formalism_MainNotions_DIV_Lemmas_weight_frames_of_generic_frames
import Theorems.hex_c4.hex_75.Thm_Formalism_MainNotions_DIV_Lemmas_kw_of_cutSB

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
theorem _root_.solution (h : CutKW.KWsb) (D : D7) : Formalism.MainNotions.OrbitPlaces.ConclusionW D := weight_frames_of_generic_frames (kw_of_cutSB h) D
end Formalism.MainNotions.DIV.Lemmas
