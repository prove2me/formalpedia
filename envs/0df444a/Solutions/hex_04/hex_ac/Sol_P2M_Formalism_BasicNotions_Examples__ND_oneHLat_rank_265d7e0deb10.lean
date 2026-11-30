-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__ND_oneHLat_rank_265d7e0deb10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:54.192768+00:00
-- url     : https://prove2.me/submissions/4a375d7c-2666-41de-90a8-9ed4061d66d4

import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (K : Type) [Field K] [NumberField K] [StarRing K]
namespace Formalism.BasicNotions.Examples₂.ND
theorem _root_.solution : (oneHLat K).rank = 1 := by
  show Module.finrank K (Submodule.span K ((oneHLat K).L : Set (oneHLat K).V)) = 1
  rw [oneHLat_span, finrank_top]
  exact (Module.finrank_fin_fun K)
end Formalism.BasicNotions.Examples₂.ND
