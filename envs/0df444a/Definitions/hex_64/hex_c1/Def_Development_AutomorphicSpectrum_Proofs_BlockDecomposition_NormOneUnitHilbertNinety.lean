-- Prove2me | Definitions.hex_64.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneUnitHilbertNinety
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneUnitHilbertNinety
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:08.756473+00:00
-- url     : https://prove2.me/theorems/64c18d16-0747-5350-a8d2-d95d26444538
-- title:
--   Norm One Unit Hilbert Ninety
-- statement:
--   Definitions and structural lemmas for Norm One Unit Hilbert Ninety, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneUnitHilbertNinety.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_46.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConjMulEq
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.UnitNormLocal
open IsLocalRing
end GlobalTheory.CompanionTheory.UnitNormLocal


