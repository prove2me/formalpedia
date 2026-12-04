-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:52:32.628614+00:00
-- url     : https://prove2.me/submissions/39839014-a1ba-4d27-a657-1423ea4c4209

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_7c.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_pz_pos
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {a b : D.host.K} {e1 e2 f1 f2 : ℤ} (ha : Bd D lam a e1 e2) (hb : Bd D lam b f1 f2) :
    Bd D lam (a * b) (e1 + f1) (e2 + f2) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  constructor
  · rw [map_mul, norm_mul, zpow_add₀ hp0]
    exact mul_le_mul ha.1 hb.1 (norm_nonneg _) (pz_pos _).le
  · rw [map_mul, norm_mul, zpow_add₀ hp0]
    exact mul_le_mul ha.2 hb.2 (norm_nonneg _) (pz_pos _).le
end Bd
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
