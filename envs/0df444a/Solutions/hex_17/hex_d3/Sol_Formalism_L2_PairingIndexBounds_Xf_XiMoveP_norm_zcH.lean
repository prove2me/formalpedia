-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.norm_zcH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:19.404508+00:00
-- url     : https://prove2.me/submissions/737f6c1d-dbd5-4203-a5c9-484504da9715

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_56.hex_42.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_zc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution (a : ℤ_[p]) : ‖zcH a‖ = ‖a‖ := norm_zc a
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
