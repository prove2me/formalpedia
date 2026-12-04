-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.cfi_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:17:08.904203+00:00
-- url     : https://prove2.me/submissions/9223d6c4-d2a2-4416-9c20-545b0c6a5bb6

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_91.hex_fc.Thm_Formalism_L2_SG_Pf_AtPt_yP_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution (Z : LocDat D) (p : PlF D) (a : Fin (D.R.rS + 1)) : cfi Z p a * cf Z p a = 1 := by
  unfold cf cfi; rw [← mul_pow, mul_inv_cancel₀ (yP_ne Z p), one_pow]
end Formalism.L2.SG.Pf.AtPt
