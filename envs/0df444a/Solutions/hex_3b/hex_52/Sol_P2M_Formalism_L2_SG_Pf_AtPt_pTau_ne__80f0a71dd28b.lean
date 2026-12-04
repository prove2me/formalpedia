-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_AtPt_pTau_ne__80f0a71dd28b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:07:51.200161+00:00
-- url     : https://prove2.me/submissions/771cf6e5-f4d3-42fc-be10-9d06a0286fe7

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_f6.hex_9e.Thm_Formalism_L2_SG_Pf_AtPt_pTau_ne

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
variable {K : Type} [Zero K] {r : ℕ}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution (w : Point K (r + 1)) (a : Fin (r + 1)) : pTau w.1 a.val ≠ 0 :=
  pTau_ne w.1 (fun b hb => (w.2.1 b hb).1) a.val (by rw [w.2.2]; exact a.2)
end Formalism.L2.SG.Pf.AtPt
