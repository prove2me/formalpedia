-- Prove2me | solution 1 for GlobalTheory.KZ.FinLev.rel_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:37:09.830422+00:00
-- url     : https://prove2.me/submissions/37aef080-5d7f-4e67-87ce-02276175e31f

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUnStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_46.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusUpperHalfPlanePropertiesStatement
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
import Theorems.hex_27.hex_3b.Thm_GlobalTheory_KZ_FinLev_mob_mem
import Theorems.hex_6b.hex_84.Thm_GlobalTheory_KZ_FinLev_mob_mob_inv
import Theorems.hex_f7.hex_1f.Thm_GlobalTheory_FNMob_mob_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Matrix GlobalTheory.KZ Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FinLev
namespace GlobalTheory.KZ.FinLev
theorem _root_.solution {a b : ℂ → ℂ} {γ : SL(2, ℤ)} {ζ : ℂ} (hζ : ζ ≠ 0) (h : RootRel a b γ ζ) :
    RootRel a b γ⁻¹ ζ⁻¹ := by
  intro z hz
  have e := h _ (mob_mem γ⁻¹ hz)
  rw [mob_mob_inv γ hz] at e
  rw [e, ← mul_assoc, inv_mul_cancel₀ hζ, one_mul]
end GlobalTheory.KZ.FinLev
