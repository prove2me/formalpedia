-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:02:38.805058+00:00
-- url     : https://prove2.me/submissions/a6ec2a05-9817-4863-a730-6621a8612695

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_58.hex_03.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_tKc_cjK
import Theorems.hex_ba.hex_51.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_tK_cjK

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
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {D lam}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Bd
theorem _root_.solution {a : D.host.K} {e1 e2 : ℤ} (ha : Bd D lam a e1 e2) : Bd D lam (cjK D a) e2 e1 :=
  ⟨by rw [tK_cjK]; exact ha.2, by rw [tKc_cjK]; exact ha.1⟩
end Bd
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
