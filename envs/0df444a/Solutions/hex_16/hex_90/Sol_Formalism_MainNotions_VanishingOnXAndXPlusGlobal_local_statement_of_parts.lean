-- Prove2me | solution 1 for Formalism.MainNotions.VanishingOnXAndXPlusGlobal.local_statement_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:27.952269+00:00
-- url     : https://prove2.me/submissions/1fd4d0ad-efe7-444b-9a9d-c6989451d38c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.VanishingOnXAndXPlusGlobal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.VanishingOnXAndXPlusGlobal
theorem _root_.solution (D : D7) (h0 : HarishChandraFormulaStatement D) (h1 : IntegralityFromMetric D) (h2 : HodgeTateFromSandwich D) (h3 : TowerRallisLemma D) (h4 : ThetaChernBoundOfLastLine D)
    (h5 : GGFromIrreducibility D) : Stmt D := by
  rintro ⟨a1, a2, a3⟩
  have p0 := h0
  have p1 := h1 a1 p0
  have p3 := h3 p0
  exact ⟨p0, p1, h2, p3, h4 a2 p1 h2 p3, h5 a1 a3 p0 h2⟩
end Formalism.MainNotions.VanishingOnXAndXPlusGlobal
