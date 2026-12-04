-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.mem_lam_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:34.077614+00:00
-- url     : https://prove2.me/submissions/6246f578-db55-4313-9973-9f332646a40e

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_4f.hex_81.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_oE_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (κ : 𝓞 D.host.K) {w : ℂ} (hw : w ∈ lamOf D cc δ) :
    D.host.φ₀ (oE D κ) * w ∈ lamOf D cc δ := by
  induction hw using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨κ * c, cc.mul_mem_left κ hc, ?_⟩
    change D.host.φ₀ (oE D κ) * (δ * D.host.φ₀ (oE D c)) = δ * D.host.φ₀ (oE D (κ * c))
    rw [oE_mul, map_mul]
    ring
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | neg x _ h1 => rw [mul_neg]; exact neg_mem h1
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
