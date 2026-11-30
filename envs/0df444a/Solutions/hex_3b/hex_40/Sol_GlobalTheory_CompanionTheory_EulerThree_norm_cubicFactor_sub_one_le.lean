-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.norm_cubicFactor_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:42:36.308698+00:00
-- url     : https://prove2.me/submissions/1a565ed0-2845-4a29-9a82-f2c91e3a624d

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Theorems.hex_f5.hex_aa.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_param_mul
import Theorems.hex_b4.hex_ee.Thm_GlobalTheory_CompanionTheory_EulerThree_rpow_neg_le_half
import Theorems.hex_f0.hex_81.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_inv_one_sub_sub_one_le
import Theorems.hex_7c.hex_52.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_three_sub_one_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {a b c s : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hs : 1 ≤ s.re) :
    ‖cubicFactor p a b c s - 1‖ ≤ 14 * (p : ℝ) ^ (-s.re) := by
  have ht := rpow_neg_le_half hp hs
  have key : ∀ {u : ℂ}, ‖u‖ = 1 →
      ‖(1 - u * (p : ℂ) ^ (-s))⁻¹ - 1‖ ≤ 2 * (p : ℝ) ^ (-s.re) := fun hu => by
    have hn := norm_param_mul hp hu s
    have := norm_inv_one_sub_sub_one_le (x := _) (hn.le.trans ht)
    rwa [hn] at this
  have := norm_three_sub_one_le ht (key ha) (key hb) (key hc)
  simpa [cubicFactor] using this
end GlobalTheory.CompanionTheory.EulerThree
