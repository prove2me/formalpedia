-- Prove2me | solution 1 for GlobalTheory.T.gammaOneGammaZeroHomogeneousCocycles_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:32:01.821889+00:00
-- url     : https://prove2.me/submissions/f111e945-1d59-49b8-8252-7383200be05d

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GammaOneGammaZeroHomogeneousCocyclesFinite
import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_7c.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GammaOneGammaZeroHomogeneousCocyclesFiniteStatement
import Theorems.hex_d0.hex_36.Thm_GlobalTheory_KZ_BettiB_module_finite_z1_padicInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l w : ℕ) [Fact l.Prime], 0 < N → Module.Finite ℤ_[l] (Z1 N l w) := by
  first | exact @GlobalTheory.KZ.BettiB.module_finite_z1_padicInt | exact GlobalTheory.KZ.BettiB.module_finite_z1_padicInt | (intros; apply GlobalTheory.KZ.BettiB.module_finite_z1_padicInt <;> assumption)
end _root_.GlobalTheory.T
