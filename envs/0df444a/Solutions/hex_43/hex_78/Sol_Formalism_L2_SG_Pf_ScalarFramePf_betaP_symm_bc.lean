-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.betaP_symm_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:15.115841+00:00
-- url     : https://prove2.me/submissions/a99ee95d-cf1c-49d1-a5a2-77091950e21a

import Mathlib
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_2b.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfB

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
variable {D : D7} (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (x : (VS D).V) :
    (betaP p β).symm (baseChange₂ D p x) = baseChange₂ D p (β.symm x) := by
  show betaL p (β.symm : (VS D).V →ₗ[D.host.E] (VS D).V) (baseChange₂ D p x) = _
  rw [betaL_bc]
  rfl
end Formalism.L2.SG.Pf.ScalarFramePf
