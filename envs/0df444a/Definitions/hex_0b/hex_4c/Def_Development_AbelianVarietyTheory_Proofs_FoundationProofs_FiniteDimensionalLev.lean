-- Prove2me | Definitions.hex_0b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLev
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLev
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T16:04:17.58671+00:00
-- url     : https://prove2.me/theorems/0b4c80de-61c7-508a-981d-9dc196be7325
-- title:
--   Finite Dimensional Lev
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Lev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalLev.lean

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientIntegralHolomorphic
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnits
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionSlTwoIntInvariantStatement
import Definitions.hex_67.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionTendstoConstTermExponentialStatement
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstOfSlTwoIntInvariantBoundedUpperHalfPlaneStatement
import Definitions.hex_5a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesPowOfLeadingQInvStatement
import Definitions.hex_41.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalFixedFieldMapOfFiniteIndexStatement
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
open GlobalTheory.KZ
namespace GlobalTheory.K4.LevFin
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end GlobalTheory.K4.LevFin
namespace GlobalTheory.K4
end GlobalTheory.K4


