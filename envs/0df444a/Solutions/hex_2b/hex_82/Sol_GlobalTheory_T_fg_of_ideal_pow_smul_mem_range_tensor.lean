-- Prove2me | solution 1 for GlobalTheory.T.fg_of_ideal_pow_smul_mem_range_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:33:37.857093+00:00
-- url     : https://prove2.me/submissions/9011e22f-6ce8-4c0f-8913-d26da3db0a10

import Mathlib
import Definitions.hex_06.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgOfSaturatedIdealPowerIntoImage
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_cb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgOfSaturatedIdealPowerIntoImageStatement
import Theorems.hex_e0.hex_27.Thm_GlobalTheory_fg_of_saturated_ideal_power_into_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] (I : Ideal S), (∀ (k : ℕ) (c : FractionRing S), (∀ a ∈ I ^ k, IsLocalization.IsInteger S (a • c)) → IsLocalization.IsInteger S c) → ∀ (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M] (N : Submodule S (FractionRing S ⊗[S] M)), (∀ z ∈ N, ∃ k : ℕ, ∀ a ∈ I ^ k, a • z ∈ LinearMap.range (TensorProduct.mk S (FractionRing S) M 1)) → N.FG := by
  first | exact @GlobalTheory.fg_of_saturated_ideal_power_into_image | exact GlobalTheory.fg_of_saturated_ideal_power_into_image | (intros; apply GlobalTheory.fg_of_saturated_ideal_power_into_image <;> assumption)
end _root_.GlobalTheory.T
