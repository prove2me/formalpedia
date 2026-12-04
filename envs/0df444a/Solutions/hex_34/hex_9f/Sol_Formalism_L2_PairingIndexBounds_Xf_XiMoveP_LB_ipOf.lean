-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.LB.ipOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:58.719385+00:00
-- url     : https://prove2.me/submissions/92d6944c-4bd4-4d23-8b4f-2fb186c37f32

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_8f.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_sub
import Theorems.hex_69.hex_84.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_coord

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
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {La' : AddSubgroup (VC D N N')} {r : ℕ}
  {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace LB
theorem _root_.solution (h : LB D cc δ p La' b) {ξ : Fin r → D.host.K} (hξ : cv D cc δ b ξ ∈ La') (i : Fin r) :
    Ip D lam (ξ i) := by
  obtain ⟨ζ, h1, h2⟩ := h.coord lam hξ
  have : ξ - ζ = 0 := h.li _ (by rw [cv_sub, h1, sub_self])
  rw [sub_eq_zero.mp this]
  exact h2 i
end LB
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
