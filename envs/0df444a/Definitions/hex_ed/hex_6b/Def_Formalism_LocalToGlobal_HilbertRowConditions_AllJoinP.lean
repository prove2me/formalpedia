-- Prove2me | Definitions.hex_ed.hex_6b.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoinP
-- name    : Formalism_LocalToGlobal_HilbertRowConditions_AllJoinP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T17:56:09.460781+00:00
-- url     : https://prove2.me/theorems/ed6bb536-ee8b-568d-b50c-978f8d534f47
-- title:
--   All Join P
-- statement:
--   Definitions and structural lemmas for All Join P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/AllJoinP.lean

import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoin
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.dupNamespace false
namespace Formalism.L2.GlobalTheoryTheory.AllJoin
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN Formalism.L2.GlobalTheoryTheory.ConcNWeight
section One
variable {D : D7}
end One
section Rec
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
def AllJoin (_R : Formalism.L2.RecT ex) (A : AllRows D) : Prop := LabelCountGoodInjective A ∧ AllJoinA A
end Rec
end Formalism.L2.GlobalTheoryTheory.AllJoin
end


