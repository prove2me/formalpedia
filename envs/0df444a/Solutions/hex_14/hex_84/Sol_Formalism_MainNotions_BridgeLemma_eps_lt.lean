-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.eps_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:57:36.794884+00:00
-- url     : https://prove2.me/submissions/20d6be26-c0d9-4835-824d-a2725422db4b

import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (Fm : FamP eps) : eps < 1 / 52 := by
  obtain ⟨i0⟩ := Fm.Ix_zero
  have h := (Fm.L 0 i0).sc.eps_lt
  rwa [Fm.L_eps] at h
end Formalism.MainNotions.BridgeLemma
