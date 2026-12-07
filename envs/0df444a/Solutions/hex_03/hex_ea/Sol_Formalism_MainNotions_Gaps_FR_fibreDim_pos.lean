-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.FR.fibreDim_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:17:03.904033+00:00
-- url     : https://prove2.me/submissions/5a27c949-d92b-482d-a583-cdfff8e8cc2b

import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Definitions.hex_46.hex_88.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FibreRankGat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FR
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂.NZ
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R)
namespace Formalism.MainNotions.Gaps.FR
theorem _root_.solution : 0 < fibreDim hc := Finset.prod_pos fun ρ _ => (dimV_hc (hc ρ)).choose_spec.1
end Formalism.MainNotions.Gaps.FR
