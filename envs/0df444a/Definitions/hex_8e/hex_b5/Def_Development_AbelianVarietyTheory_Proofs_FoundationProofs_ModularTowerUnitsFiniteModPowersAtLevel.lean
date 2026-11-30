-- Prove2me | Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:58:02.57575+00:00
-- url     : https://prove2.me/theorems/8eb5e38b-4f75-5717-a884-aa04333e3178
-- title:
--   Modular Tower Units Finite Mod Powers At Level
-- statement:
--   Definitions and structural lemmas for Modular Tower Units Finite Mod Powers At Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerUnitsFiniteModPowersAtLevel.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUnStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_46.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusUpperHalfPlanePropertiesStatement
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
namespace GlobalTheory.KZ.FinLev
end GlobalTheory.KZ.FinLev
namespace GlobalTheory.KZ.FinLev
def RootRel (a b : ℂ → ℂ) (γ : SL(2, ℤ)) (ζ : ℂ) : Prop :=
  ∀ z ∈ Hs, a (mob (ofSL γ) z) * b z = ζ * (a z * b (mob (ofSL γ) z))
end GlobalTheory.KZ.FinLev
namespace GlobalTheory.KZ.FinLev
end GlobalTheory.KZ.FinLev
namespace GlobalTheory.KZ.FinLev
end GlobalTheory.KZ.FinLev


