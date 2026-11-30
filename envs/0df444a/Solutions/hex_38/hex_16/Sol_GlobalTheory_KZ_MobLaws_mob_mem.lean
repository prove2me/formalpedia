-- Prove2me | solution 1 for GlobalTheory.KZ.MobLaws.mob_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:59:07.839439+00:00
-- url     : https://prove2.me/submissions/9db30932-1eb3-4952-81ad-bb2e3a5b0102

import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLaws
import Theorems.hex_a6.hex_53.Thm_GlobalTheory_KZ_MobLaws_det_pos
import Theorems.hex_1d.hex_f0.Thm_GlobalTheory_KZ_MobLaws_den_ne
import Theorems.hex_0c.hex_89.Thm_GlobalTheory_KZ_MobLaws_im_mob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MobLaws
namespace GlobalTheory.KZ.MobLaws
theorem _root_.solution (g : GQ) {z : ℂ} (hz : z ∈ Hs) : mob g z ∈ Hs := by
  show 0 < (mob g z).im
  rw [im_mob]
  have hy : 0 < z.im := hz
  have hd : (0:ℝ) < ((ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 : ℚ) : ℝ) := by exact_mod_cast det_pos g
  exact div_pos (mul_pos hd hy) (Complex.normSq_pos.2 (den_ne g hz))
end GlobalTheory.KZ.MobLaws
