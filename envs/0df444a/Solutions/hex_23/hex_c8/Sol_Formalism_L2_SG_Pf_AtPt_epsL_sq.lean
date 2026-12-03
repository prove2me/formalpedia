-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.epsL_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:00:06.401359+00:00
-- url     : https://prove2.me/submissions/2440493a-c79d-490a-be77-67e678eeedd0

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_f3.hex_75.Thm_P2M_Formalism_L2_SG_Pf_AtPt_sgn_sq__1c3bd76f816e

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution (l : ℕ) (hl : l ≤ D.R.rS + 1) : epsL (D := D) D.R.rS l hl * epsL (D := D) D.R.rS l hl = 1 := by
  unfold epsL
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun b _ => sgn_sq' D.R.rS _
end Formalism.L2.SG.Pf.AtPt
