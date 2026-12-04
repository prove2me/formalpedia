-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.rcm_ninf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:45:41.438091+00:00
-- url     : https://prove2.me/submissions/4f0cb8e0-80d7-4edc-8e89-3e99859d226d

import Mathlib
import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Theorems.hex_38.hex_ca.Thm_Formalism_L2_SG_Pf_UnipB_inN_of_pat
import Theorems.hex_4d.hex_77.Thm_Formalism_L2_SG_Pf_UnipB_pat_of_mem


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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open Formalism.L2.SG.Full
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (u : D.what₂.Word) (s : X.B.I.Ginf) :
    s ∈ X.NinfU u ↔ ∀ v, InPat (lvk X) 1 (Mv X v s - 1) :=
  ⟨fun hs v => pat_of_mem X u v hs, fun h v => inN_of_pat X u v (uMat (s v)) (h v)⟩
end Formalism.L2.SG.TermOp.Vanish
