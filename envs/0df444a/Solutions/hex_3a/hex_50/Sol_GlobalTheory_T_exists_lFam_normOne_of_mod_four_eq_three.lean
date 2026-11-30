-- Prove2me | solution 1 for GlobalTheory.T.exists_lFam_normOne_of_mod_four_eq_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:52:33.367987+00:00
-- url     : https://prove2.me/submissions/4ab314f5-231d-4d7a-9ad1-983cc2e1ca70

import Mathlib
import Definitions.hex_be.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLFamRay
import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_19.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLFamRayStatement
import Theorems.hex_03.hex_e3.Thm_GlobalTheory_Hk_exists_lFam_ray


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ d M : ℕ, d.Prime → d % 4 = 3 → 100 ≤ d → 3 ≤ M → ∃ 𝓕 : LFam, 𝓕.B = (4 * (d : ℝ) * (M : ℝ) ^ 2) ∧ ∀ p : ℕ, p.Prime → 𝓕.lam 0 p ≠ 0 → GlobalTheory.Mem.An.NormOne d M p := by
  first | exact @GlobalTheory.Hk.exists_lFam_ray | exact GlobalTheory.Hk.exists_lFam_ray | (intros; apply GlobalTheory.Hk.exists_lFam_ray <;> assumption)
end _root_.GlobalTheory.T
