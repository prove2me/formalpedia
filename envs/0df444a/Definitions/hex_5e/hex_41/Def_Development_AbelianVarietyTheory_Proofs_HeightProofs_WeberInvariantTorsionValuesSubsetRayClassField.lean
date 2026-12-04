-- Prove2me | Definitions.hex_5e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantTorsionValuesSubsetRayClassField
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantTorsionValuesSubsetRayClassField
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:56:42.646113+00:00
-- url     : https://prove2.me/theorems/5e412b33-07c5-5062-8dc1-619211b609b4
-- title:
--   Weber Invariant Torsion Values Subset Ray Class Field
-- statement:
--   Definitions and structural lemmas for Weber Invariant Torsion Values Subset Ray Class Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberInvariantTorsionValuesSubsetRayClassField.lean

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_21.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberSetSubsetRayField
import Definitions.hex_17.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PrincipalRayPrimesSplitCompletelyWeberValuesStatement
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardEqIffStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
namespace GlobalTheory.FieldSize.InRayAny
end GlobalTheory.FieldSize.InRayAny


