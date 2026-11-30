-- Prove2me | solution 1 for Formalism.L2.SG.Pf.xflag_mono_td
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:03:25.704053+00:00
-- url     : https://prove2.me/submissions/4104ba06-2444-4ba0-813d-b4926228097f

import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {T : E} (F : LFlag S r T) {j k : ℕ} (h : j ≤ k) : Xflag F j ≤ Xflag F k := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro i hi
  exact lt_of_lt_of_le hi h
end Formalism.L2.SG.Pf
