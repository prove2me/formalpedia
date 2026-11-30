-- Prove2me | solution 1 for Formalism.L2.G.Pend.nuv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:07.326995+00:00
-- url     : https://prove2.me/submissions/50f15dc6-5de6-4c3d-9f24-3f8d80e63440

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_87.hex_41.Thm_Formalism_L2_G_Pend_blk_eq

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
theorem _root_.solution (v : X.Pl) (j : ℕ) (s : Fin (X.G.P.n' v)) (i : ℕ) (h0 : NN X.G.P.m X.t j < i) :
    X.nuv v (j + 1) s i = 0 := by
  unfold Sys.nuv nu
  have hk : X.G.P.m + 1 < i := by unfold NN at h0; omega
  rw [if_neg (by omega)]
  split_ifs with h2
  · rw [blk_eq X.G.P.m X.t j i h0 h2.2]
    show -X.Fl.w v (j + 1) s + X.Fl.w v (j + 1) s = 0
    ring
  · rfl
end Formalism.L2.G.Pend
