-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.OXModel.setLam_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:31:45.922564+00:00
-- url     : https://prove2.me/submissions/97431e9f-743e-4850-bd80-917709ffc52a

import Mathlib
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Definitions.hex_a4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLamAreShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.OXModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Top.Bl.OXModel
theorem _root_.solution {D : D7} (X : DivX D) (l) (j σ) {e} (h : e ≠ D.what₂.embLL) : (setLam X l).logLam j σ e = l j σ e := if_neg h
end GlobalTheory.Mem.Top.Bl.OXModel
