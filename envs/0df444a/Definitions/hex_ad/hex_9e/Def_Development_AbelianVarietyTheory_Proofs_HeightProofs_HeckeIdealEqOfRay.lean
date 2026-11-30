-- Prove2me | Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:43:16.044038+00:00
-- url     : https://prove2.me/theorems/ad9e080f-80cd-4e58-9def-760a27b5f457
-- title:
--   Hecke Ideal Eq Of Ray
-- statement:
--   Definitions and structural lemmas for Hecke Ideal Eq Of Ray, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HeckeIdealEqOfRay.lean

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_4b.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PowEqPowIffModEqOfIsPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FieldSize GlobalTheory.NT
open scoped IntermediateField nonZeroDivisors
namespace GlobalTheory.FieldSize.RayDegree
section General
variable {R : Type} [CommRing R] [IsDedekindDomain R] {m : Ideal R}
end General
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {𝔮 : Ideal (𝓞 K)}
end GlobalTheory.FieldSize.RayDegree


