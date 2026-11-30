-- Prove2me | Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:36:45.896843+00:00
-- url     : https://prove2.me/theorems/5422720e-216b-4d7e-a49c-c4290b63fee3
-- title:
--   Exists Invariant Lift
-- statement:
--   Definitions and structural lemmas for Exists Invariant Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub


set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
namespace GlobalTheory.ThLift
def rhoH {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (H : Subgroup SL(2, ℤ)) :
    H →* (X.K ≃ₐ[Ω] X.K) where
  toFun γ := X.sl (ofSL ((γ : SL(2, ℤ))⁻¹))
  map_one' := by ext x; simp [X.sl_one]
  map_mul' γ γ' := by
    ext x
    simp only [Subgroup.coe_mul, mul_inv_rev, map_mul, X.sl_mul, AlgEquiv.mul_apply]
end GlobalTheory.ThLift


