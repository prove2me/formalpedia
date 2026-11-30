-- Prove2me | solution 1 for Formalism.L2.G.Pend.neg_last_le_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:59:03.28548+00:00
-- url     : https://prove2.me/submissions/880b8001-ff94-41d8-a6d4-27337cd0784c

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_e7.hex_f6.Thm_Formalism_L2_G_Pend_w_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) {b : ℕ} (hb : 1 ≤ b) :
    -(X.G.P.lam0 v s (Fin.last X.G.P.m)) ≤ X.Fl.w v b s :=
  ((le_max_right _ _).trans (X.Fl.w_ge v s)).trans (w_le X v s le_rfl hb)
end Formalism.L2.G.Pend
