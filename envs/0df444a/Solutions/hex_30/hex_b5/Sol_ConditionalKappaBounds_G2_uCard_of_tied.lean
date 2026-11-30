-- Prove2me | solution 1 for ConditionalKappaBounds.G2.uCard_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:57.076055+00:00
-- url     : https://prove2.me/submissions/ced857b8-aeca-43c8-9554-dfc65453d377

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_0c.hex_bd.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_UCardChoose
import Definitions.hex_3e.hex_1e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GeoProdPow
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Theorems.hex_dd.hex_0a.Thm_Formalism_L2_NExpTied_uCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ConditionalKappaBounds ConditionalKappaBounds.G2
open Formalism.BasicNotions Formalism.MainNotions
namespace ConditionalKappaBounds.G2
theorem _root_.solution (D : D7) (T : Formalism.L2.NExpTied D) : UCard D := by
  unfold UCard
  rw [Formalism.L2.NExpTied.uCard T]
  push_cast
  ring
end ConditionalKappaBounds.G2
