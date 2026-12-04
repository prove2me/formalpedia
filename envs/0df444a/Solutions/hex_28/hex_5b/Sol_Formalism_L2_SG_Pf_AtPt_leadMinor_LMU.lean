-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.leadMinor_LMU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:07:29.681213+00:00
-- url     : https://prove2.me/submissions/2f3a7b5c-8c49-44b3-859c-d9e1340cfd70

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_15.hex_e8.Thm_Formalism_L2_SG_Pf_AtPt_submatrix_LMU
import Theorems.hex_65.hex_b7.Thm_Formalism_L2_SG_Pf_AtPt_isLo_sub
import Theorems.hex_4a.hex_ef.Thm_Formalism_L2_SG_Pf_AtPt_isUp_sub
import Theorems.hex_5c.hex_ee.Thm_Formalism_L2_SG_Pf_AtPt_det_lo
import Theorems.hex_74.hex_82.Thm_Formalism_L2_SG_Pf_AtPt_det_up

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
theorem _root_.solution {L M U : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E} (hL : IsLo L) (hU : IsUp U)
    (l : ℕ) : leadMinorE (L * M * U) l = leadMinorE M l := by
  unfold leadMinorE
  split_ifs with hl
  · rw [submatrix_LMU hL hU hl, Matrix.det_mul, Matrix.det_mul, det_lo (isLo_sub hL hl), det_up (isUp_sub hU hl),
      one_mul, mul_one]
  · rfl
end Formalism.L2.SG.Pf.AtPt
