-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrob.norm_wK_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:56:25.689274+00:00
-- url     : https://prove2.me/submissions/8dff15ad-aed9-444f-b555-1b8dd4d69ec3

import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_48.hex_0d.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_FrobeniusSqIterateTeichmuller
import Definitions.hex_6c.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrob
import Theorems.hex_d4.hex_06.Thm_Formalism_L2_G_Pend_norm_wToC_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrob
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.KerInert.RepFrame
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.KerInert.RepFrob
theorem _root_.solution (x : WW p) : ‖wK p x‖ ≤ 1 := Formalism.L2.G.Pend.norm_wToC_le p x
end Formalism.L2.KerInert.RepFrob
