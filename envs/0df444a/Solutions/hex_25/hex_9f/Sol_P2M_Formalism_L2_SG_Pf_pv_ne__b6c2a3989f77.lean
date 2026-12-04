-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_pv_ne__b6c2a3989f77
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:19:10.450038+00:00
-- url     : https://prove2.me/submissions/a1ea4ac8-3553-4852-822f-10fe74dcc4e9

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_ee.hex_ad.Thm_Formalism_L2_SG_Pf_pv_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (p : Point K N) (a : Fin N) : pv p.1 a ≠ 0 :=
  pv_ne p.1 p.2.1 a (by rw [p.2.2]; exact a.isLt)
end Formalism.L2.SG.Pf
