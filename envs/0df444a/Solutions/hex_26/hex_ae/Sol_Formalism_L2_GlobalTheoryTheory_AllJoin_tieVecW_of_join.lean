-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.AllJoin.tieVecW_of_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:37:35.666881+00:00
-- url     : https://prove2.me/submissions/1b316a47-5c55-4b5e-95e8-da552543dcae

import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoin
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_ed.hex_6b.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoinP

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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.AllJoin
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN Formalism.L2.GlobalTheoryTheory.ConcNWeight
variable {D : D7}
namespace Formalism.L2.GlobalTheoryTheory.AllJoin
theorem _root_.solution {A : AllRows D} (hJ : AllJoinA A) : TieVecW A := by
  obtain ⟨ψ₀, hψ, h⟩ := hJ.level
  exact ⟨ψ₀, hψ, fun k v => Or.inr (h k v)⟩
end Formalism.L2.GlobalTheoryTheory.AllJoin
