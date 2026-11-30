-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rho_upper_bound_small_depth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:13.869308+00:00
-- url     : https://prove2.me/submissions/896ba855-a8fb-475c-bf1b-aac7710af00b

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Theorems.hex_a3.hex_ae.Thm_Formalism_MainNotions_flipOneThree_Pf_restEdgeCountSrc
import Theorems.hex_68.hex_a3.Thm_Formalism_MainNotions_flipOneThree_Pf_rho_upper_bound_of_edge_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : RhoUpperBoundSmallDepth := by
  exact rho_upper_bound_of_edge_count restEdgeCountSrc
end Formalism.MainNotions.flipOneThree.Pf
