-- Prove2me | Definitions.hex_58.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixedValuationEqZpowPrimeRatAlgClosure
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixedValuationEqZpowPrimeRatAlgClosure
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T15:02:08.072854+00:00
-- url     : https://prove2.me/theorems/58a38ff5-73b4-5d04-a856-71e9b07accc1
-- title:
--   Inertia Fixed Valuation Eq Zpow Prime Rat Alg Closure
-- statement:
--   Definitions and structural lemmas for Inertia Fixed Valuation Eq Zpow Prime Rat Alg Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaFixedValuationEqZpowPrimeRatAlgClosure.lean

import Mathlib
import Definitions.hex_6a.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsDirichletCharacterSmoothed
import Definitions.hex_bb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingFixedFieldInertia
import Definitions.hex_70.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOfValuationRingFixedFieldInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col
namespace GlobalTheory.InertiaFixedValue
open GlobalTheory.Published.AbVarRed IsLocalRing
end GlobalTheory.InertiaFixedValue


