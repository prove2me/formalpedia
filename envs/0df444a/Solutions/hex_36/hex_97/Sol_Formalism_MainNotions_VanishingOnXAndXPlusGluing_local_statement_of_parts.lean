-- Prove2me | solution 1 for Formalism.MainNotions.VanishingOnXAndXPlusGluing.local_statement_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:41.142009+00:00
-- url     : https://prove2.me/submissions/70dd3d32-b803-4a45-a546-9ec5af6249cb

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Theorems.hex_a8.hex_bc.Thm_Formalism_MainNotions_VanishingOnXAndXPlusGluing_setting_claims_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.VanishingOnXAndXPlusGluing
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.VanishingOnXAndXPlusGluing
theorem _root_.solution (D : D7) (h0 : GluingBaseStatement D) (h1 : IntegralityFromMetric D) (h2 : HodgeTateFromSandwich D) (hA2 : PrvA2OfGlobalModelA0Cond D) (h3 : TowerRallisLemma D)
    (hA3 : ConditionalHyperplaneRank D) (h4 : ThetaChernBoundOfLastLine D) : Stmt D ∧ SettingFromHypotheses D :=
  ⟨fun ⟨a1, a2, a3⟩ => ⟨h1 a1 h0, h2, h3 a2 (h1 a1 h0) h2 (hA2 h0), h4 a1 a3 h2 (hA3 h0)⟩,
    fun _ => (setting_claims_iff D).2 ⟨h0, hA2 h0, hA3 h0⟩⟩
end Formalism.MainNotions.VanishingOnXAndXPlusGluing
