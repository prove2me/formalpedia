-- Prove2me | Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialInPrimitiveRootOfInertiaFixed
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialInPrimitiveRootOfInertiaFixed
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T15:48:41.594283+00:00
-- url     : https://prove2.me/theorems/bc6bd10c-4894-59be-8f6d-51c47609a9e5
-- title:
--   Exists Polynomial In Primitive Root Of Inertia Fixed
-- statement:
--   Definitions and structural lemmas for Exists Polynomial In Primitive Root Of Inertia Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPolynomialInPrimitiveRootOfInertiaFixed.lean

import Mathlib
import Definitions.hex_6a.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsDirichletCharacterSmoothed
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixedValuationEqZpowPrimeRatAlgClosureStatement
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialInertiaFixedEvalEqStatement
import Definitions.hex_15.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationZetaSubOnePowTotientStatement
import Definitions.hex_18.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemOfSumMulPowMemOfValuationZpowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col
end


