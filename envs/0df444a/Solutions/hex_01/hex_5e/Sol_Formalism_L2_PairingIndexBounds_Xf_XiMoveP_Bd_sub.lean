-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:39:12.753741+00:00
-- url     : https://prove2.me/submissions/5f639c18-fdc7-48e3-b04c-76cc537b4352

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_6b.hex_62.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sub_le__917b9117c8c1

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
theorem _root_.solution {a b : D.host.K} {e1 e2 : ℤ} (ha : Bd D lam a e1 e2) (hb : Bd D lam b e1 e2) :
    Bd D lam (a - b) e1 e2 :=
  ⟨by rw [map_sub]; exact norm_sub_le' ha.1 hb.1, by rw [map_sub]; exact norm_sub_le' ha.2 hb.2⟩
end Bd
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
